#!/usr/bin/env python3
"""Unit tests for scripts/audit_editions_scope.py."""
from __future__ import annotations

import copy
import contextlib
import gzip
import io
import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import audit_editions_scope as aes  # noqa: E402


def _load_live_inputs() -> tuple[dict, dict, str, str]:
    editions = json.loads(
        (REPO_ROOT / "docs" / "data" / "editions.json").read_text(encoding="utf-8")
    )
    summary = json.loads(
        (REPO_ROOT / "data" / "kernel_backbone_summary.json").read_text(encoding="utf-8")
    )
    spec = (REPO_ROOT / "SPEC.md").read_text(encoding="utf-8")
    tracker = (REPO_ROOT / "docs" / "tracker.html").read_text(encoding="utf-8")
    return editions, summary, spec, tracker


def _row_by_label(editions: dict, label: str) -> dict:
    for row in editions["rows"]:
        if row["label"] == label:
            return row
    raise KeyError(label)


class TestAuditEditionsScope(unittest.TestCase):
    def test_live_repo_passes(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        report = aes.audit_editions(
            editions_data=editions,
            summary_data=summary,
            spec_text=spec,
            tracker_html=tracker,
        )
        self.assertTrue(report["ok"], report["errors"])
        self.assertGreater(report["checks_passed"], 70)
        self.assertEqual(report["errors"], [])

    def test_rejects_decl_lines_in_code_lines_row(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        _row_by_label(mut, "Code lines (no comments or blanks)")["values"][0] = 10737728
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("Code lines (no comments or blanks)" in e for e in report["errors"]),
            report["errors"],
        )

    def test_rejects_full_cone_library_constants_in_alpoge_column(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        _row_by_label(mut, "Constants in the proof cone")["values"][0] = 1484729
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("project-only constant count" in e for e in report["errors"]),
            report["errors"],
        )

    def test_rejects_declarations_labeled_as_constants(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        _row_by_label(mut, "Constants in the proof cone")["values"][0] = 804912
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("must exceed Declarations in the proof cone" in e for e in report["errors"]),
            report["errors"],
        )

    def test_rejects_retracted_mathlib_archive_claim(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        mut["alpoge_archive_scope"] = (
            "175,187 files under src/ plus 136,266 Mathlib files (SPEC.md §1)."
        )
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(any("136,266" in e for e in report["errors"]), report["errors"])

    def test_rejects_missing_alpoge_archive_flag(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        _row_by_label(mut, "Source size").pop("alpoge_archive")
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("alpoge_archive=true" in e for e in report["errors"]),
            report["errors"],
        )

    def test_rejects_derived_ratio_and_inversion_drift(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut = copy.deepcopy(editions)
        _row_by_label(mut, "Non-whitespace characters per code line")["values"][1] = 47.00
        mut["export_inversion"]["compact_vs_readable_export_pct"] = 14.0
        mut["cross_repo_pairing"]["grh_only_total"] = 728
        report = aes.audit_editions(mut, summary, spec, tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("Non-whitespace characters per code line" in e for e in report["errors"])
        )
        self.assertTrue(
            any("compact_vs_readable_export_pct" in e for e in report["errors"])
        )
        self.assertTrue(
            any("common_path_modules" in e for e in report["errors"])
        )

    def test_rejects_tracker_library_note_drift(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        mut_tracker = tracker.replace("214,545", "999,999")
        report = aes.audit_editions(editions, summary, spec, mut_tracker)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("excluded library subtotal" in e for e in report["errors"]),
            report["errors"],
        )

    def test_strip_lean_comments_handles_nesting_and_strings(self) -> None:
        sample = (
            'def s := "-- not comment /- neither -/" -- real line comment\n'
            '/- outer /- nested -/ still outer -/\n'
            'theorem t : True := by trivial; -- trailing\n'
        )
        stripped = aes.strip_lean_comments(sample)
        self.assertIn('"-- not comment /- neither -/"', stripped)
        self.assertNotIn("real line comment", stripped)
        self.assertNotIn("nested", stripped)
        self.assertNotIn("trailing", stripped)
        self.assertIn("theorem t : True := by trivial;", stripped)

    def test_synthetic_tree_and_kernel_db_reproduction(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            src.mkdir()
            (src / "A.lean").write_text(
                "-- header comment\n"
                "def alpha := 1; -- ok\n"
                "/- block\n"
                "  /- inner -/\n"
                "-/\n"
                'def beta := "x--y"\n',
                encoding="utf-8",
            )
            (src / "Sub").mkdir()
            (src / "Sub" / "B.lean").write_text(
                "theorem gamma : True := by\n"
                "  trivial; trivial\n",
                encoding="utf-8",
            )

            measured = aes.scan_lean_tree(src)
            self.assertEqual(measured["files"], 2)
            self.assertEqual(measured["raw_lines"], 8)
            self.assertEqual(measured["code_lines"], 4)
            self.assertEqual(measured["semis"], 2)
            self.assertEqual(measured["semis_per_1k_code_lines"], 500.0)

            db_path = root / "index.sqlite"
            con = sqlite3.connect(db_path)
            con.execute(
                "CREATE TABLE decls (name TEXT, in_cone INTEGER, is_internal INTEGER)"
            )
            con.executemany(
                "INSERT INTO decls VALUES (?, ?, ?)",
                [
                    ("a", 1, 0),
                    ("a._aux", 1, 1),
                    ("b", 1, 0),
                    ("dead", 0, 0),
                ],
            )
            con.commit()
            con.close()

            db_metrics = aes.load_kernel_db(db_path)
            self.assertEqual(
                db_metrics,
                {
                    "kernel_constants": 4,
                    "cone_constants": 3,
                    "user_cone_decls": 2,
                    "missing_columns": [],
                },
            )

            editions, _, _, _ = _load_live_inputs()
            mut = copy.deepcopy(editions)
            for label, key in aes.TREE_ROW_MAP:
                _row_by_label(mut, label)["values"][1] = measured[key]
            _row_by_label(mut, "Kernel constants")["values"][1] = 4
            _row_by_label(mut, "Constants in the proof cone")["values"][1] = 3
            _row_by_label(mut, "Declarations in the proof cone")["values"][1] = 2
            mut["cross_repo_pairing"]["grh_modules"] = 2
            mut["cross_repo_pairing"]["common_path_modules"] = 2
            mut["cross_repo_pairing"]["grh_only_total"] = 0
            mut["cross_repo_pairing"]["grh_only_covered"] = 0
            mut["cross_repo_pairing"]["non_identical_pairs_accepted"] = 0
            mut["cross_repo_pairing"]["high_confidence_pairs"] = 0
            mut["cross_repo_pairing"]["high_confidence_genuine_shorter"] = 0
            mut["cross_repo_pairing"]["high_confidence_1to1_genuine_shorter"] = 0
            mut["cross_repo_pairing"]["compact_modules"] = 794
            mut["cross_repo_pairing"]["compact_only_total"] = 792
            mut["cross_repo_pairing"]["compact_only_covered"] = 792
            c_cl = _row_by_label(mut, "Code lines (no comments or blanks)")["values"][2]
            mut["export_inversion"]["compact_vs_readable_code_lines_pct"] = round(
                (c_cl - measured["code_lines"]) * 100.0 / measured["code_lines"], 1
            )

            report = aes.audit_editions(
                editions_data=mut,
                trees={"grh_readable": measured},
                kernel_dbs={"grh_readable": db_metrics},
            )
            self.assertTrue(report["ok"], report["errors"])

            # Mutating one tree value must fail reproduction
            bad_tree = dict(measured)
            bad_tree["tokens"] = int(bad_tree["tokens"]) + 1
            bad_report = aes.audit_editions(
                editions_data=mut,
                trees={"grh_readable": bad_tree},
            )
            self.assertFalse(bad_report["ok"])
            self.assertTrue(any("Lean tokens" in e for e in bad_report["errors"]))

    def test_synthetic_alpoge_export_reproduction(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            exp = Path(tmp)
            with gzip.open(exp / "directories.csv.gz", "wt", encoding="utf-8", newline="") as f:
                f.write("level,dir,files,files_in_cone,lines,decls,decls_in_cone,lines_in_cone\n")
                f.write("0,src,10,8,500,20,15,300\n")
                f.write("1,src/Development,7,6,350,14,11,220\n")
                f.write("1,src/Formalism,3,2,150,6,4,80\n")
            with gzip.open(exp / "decls.csv.gz", "wt", encoding="utf-8", newline="") as f:
                f.write("decl,origin,in_cone,lines\n")
                for i in range(15):
                    f.write(f"Proj.d{i},project,true,20\n")
                for i in range(5):
                    f.write(f"Proj.dead{i},project,false,10\n")
            with gzip.open(exp / "constants.csv.gz", "wt", encoding="utf-8", newline="") as f:
                f.write("const,origin,in_cone\n")
                for i in range(25):
                    f.write(f"Proj.c{i},project,true\n")
                for i in range(6):
                    f.write(f"Mathlib.c{i},mathlib,true\n")
                f.write("Core.c0,core,true\n")
                f.write("Batteries.c0,batteries,true\n")
                f.write("Aesop.c0,aesop,true\n")
                f.write("Core.dead,core,false\n")

            loaded = aes.load_alpoge_export(exp)
            self.assertEqual(loaded["top_dirs"], ["src/Development", "src/Formalism"])
            self.assertEqual(loaded["constants"]["project_cone"], 25)
            self.assertEqual(loaded["constants"]["full_cone"], 34)
            self.assertEqual(loaded["constants"]["library_cone"], 9)

            editions, _, _, _ = _load_live_inputs()
            mut = copy.deepcopy(editions)
            _row_by_label(mut, "Files")["values"][0] = 10
            _row_by_label(mut, "Raw lines")["values"][0] = 500
            _row_by_label(mut, "Declaration lines in the proof cone")["values"][0] = 300
            _row_by_label(mut, "Declarations in the proof cone")["values"][0] = 15
            _row_by_label(mut, "Constants in the proof cone")["values"][0] = 25

            fake_spec = (
                "`34` kernel constants (`cone-constants.txt.gz`): "
                "`25` project, `6` Mathlib, `1` Lean core, `1` Batteries, `1` Aesop"
            )
            report = aes.audit_editions(
                editions_data=mut,
                spec_text=fake_spec,
                alpoge_export=loaded,
            )
            self.assertTrue(report["ok"], report["errors"])

            # Non-src level-1 directory must fail
            bad_export = copy.deepcopy(loaded)
            bad_export["top_dirs"].append("mathlib/Algebra")
            bad_report = aes.audit_editions(
                editions_data=mut,
                spec_text=fake_spec,
                alpoge_export=bad_export,
            )
            self.assertFalse(bad_report["ok"])
            self.assertTrue(
                any("must all start with 'src/'" in e for e in bad_report["errors"])
            )

    def test_cli_exit_codes_and_json_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            missing_editions = root / "does-not-exist.json"
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = aes.main(["--editions", str(missing_editions)])
            self.assertEqual(rc, 2)
            self.assertIn("ERROR:", err.getvalue())

            missing_tree = root / "missing-src"
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = aes.main(["--tree", f"grh_readable={missing_tree}"])
            self.assertEqual(rc, 2)
            self.assertIn("ERROR:", err.getvalue())

            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = aes.main(["--tree", "malformed-arg"])
            self.assertEqual(rc, 2)
            self.assertIn("ERROR:", err.getvalue())

            missing_db = root / "missing.sqlite"
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = aes.main(["--kernel-db", f"grh_readable={missing_db}"])
            self.assertEqual(rc, 2)
            self.assertIn("ERROR:", err.getvalue())

            # Audit failure remains exit 1 (distinct from CLI/input error exit 2).
            editions, _, _, _ = _load_live_inputs()
            mut = copy.deepcopy(editions)
            _row_by_label(mut, "Code lines (no comments or blanks)")["values"][0] = 10737728
            bad_editions = root / "bad-editions.json"
            bad_editions.write_text(json.dumps(mut), encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = aes.main(["--editions", str(bad_editions)])
            self.assertEqual(rc, 1)
            self.assertIn("[FAIL]", out.getvalue())

            # --json-out writes a parseable passing report and returns 0.
            json_out = root / "nested" / "audit-report.json"
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = aes.main(["--json-out", str(json_out)])
            self.assertEqual(rc, 0, err.getvalue())
            self.assertTrue(json_out.is_file())
            written = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertTrue(written["ok"])
            self.assertGreater(written["checks_passed"], 70)
            self.assertEqual(written["errors"], [])


def _run_cli_on_copy(
    edit_editions=None,
    edit_tracker=None,
    extra_args: list[str] | None = None,
    drop: str | None = None,
) -> tuple[int, str, str]:
    """Copy the four live inputs into a temp dir, mutate one, run main() on the copies."""
    editions, summary, spec, tracker = _load_live_inputs()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if edit_editions is not None:
            edit_editions(editions)
        if edit_tracker is not None:
            new_tracker = edit_tracker(tracker)
            assert new_tracker != tracker, "tracker mutation did not apply"
            tracker = new_tracker
        paths = {
            "--editions": root / "editions.json",
            "--summary": root / "kernel_backbone_summary.json",
            "--spec": root / "SPEC.md",
            "--tracker": root / "tracker.html",
        }
        paths["--editions"].write_text(json.dumps(editions, ensure_ascii=False), encoding="utf-8")
        paths["--summary"].write_text(json.dumps(summary, ensure_ascii=False), encoding="utf-8")
        paths["--spec"].write_text(spec, encoding="utf-8")
        paths["--tracker"].write_text(tracker, encoding="utf-8")
        if drop is not None:
            paths[drop] = root / "does-not-exist"
        argv: list[str] = []
        for flag, path in paths.items():
            argv += [flag, str(path)]
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = aes.main(argv + list(extra_args or []))
        return rc, out.getvalue(), err.getvalue()


class TestAuditEditionsScopeMutations(unittest.TestCase):
    """One CLI-level mutation per regression found against the f959fa0 auditor."""

    def assertAuditFails(self, result: tuple[int, str, str], needle: str, rc: int = 1) -> None:
        got_rc, out, err = result
        self.assertEqual(got_rc, rc, out + err)
        self.assertIn(needle, err, out + err)

    def test_unmutated_copy_passes(self) -> None:
        rc, out, err = _run_cli_on_copy()
        self.assertEqual(rc, 0, out + err)
        self.assertIn("[PASS]", out)

    def test_m1_generated_at_before_measured_at(self) -> None:
        def edit(ed: dict) -> None:
            ed["generated_at"] = "2026-11-26T13:00:00+09:00"

        self.assertAuditFails(_run_cli_on_copy(edit_editions=edit), "predates cross_repo_pairing.measured_at")

    def test_m2_empty_genuine_shorter_rule(self) -> None:
        def edit(ed: dict) -> None:
            ed["cross_repo_pairing"]["genuine_shorter_rule"] = ""

        self.assertAuditFails(_run_cli_on_copy(edit_editions=edit), "genuine_shorter_rule must be a non-empty")

    def test_m3_tracker_missing_editions_fetch(self) -> None:
        self.assertAuditFails(
            _run_cli_on_copy(edit_tracker=lambda t: t.replace("./data/editions.json", "./data/editionsX.json")),
            "must fetch ./data/editions.json",
        )

    def test_m4_tracker_caption_full_cone_drift(self) -> None:
        self.assertAuditFails(
            _run_cli_on_copy(
                edit_tracker=lambda t: t.replace(
                    "full kernel cone is 1,484,729", "full kernel cone is 21,484,729"
                )
            ),
            "caption full=21484729",
        )

    def test_m5_retracted_claim_outside_edition_compare(self) -> None:
        self.assertAuditFails(
            _run_cli_on_copy(
                edit_tracker=lambda t: t.replace(
                    "<body", "<!-- archive note: 136,266 Mathlib declarations -->\n<body", 1
                )
            ),
            "retracted '136,266 Mathlib' archive claim",
        )

    def test_m6_decl_lines_exceed_raw_lines_non_alpoge(self) -> None:
        def edit(ed: dict) -> None:
            raw = _row_by_label(ed, "Raw lines")["values"][1]
            _row_by_label(ed, "Declaration lines in the proof cone")["values"][1] = raw + 1000

        self.assertAuditFails(
            _run_cli_on_copy(edit_editions=edit),
            "[grh_readable] declaration lines in the proof cone",
        )

    def test_m7_missing_required_pairing_key(self) -> None:
        def edit(ed: dict) -> None:
            ed["cross_repo_pairing"].pop("references_unplaced_low")

        self.assertAuditFails(
            _run_cli_on_copy(edit_editions=edit),
            "cross_repo_pairing.references_unplaced_low is required",
        )

    def test_m8_missing_input_paths_exit_2(self) -> None:
        for flag in ("--summary", "--spec", "--tracker", "--editions"):
            with self.subTest(flag=flag):
                self.assertAuditFails(_run_cli_on_copy(drop=flag), "ERROR:", rc=2)

    def test_m9_kernel_db_missing_cone_columns(self) -> None:
        editions, _, _, _ = _load_live_inputs()
        total = _row_by_label(editions, "Kernel constants")["values"][1]
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "no-cone-columns.sqlite"
            con = sqlite3.connect(db_path)
            con.execute("CREATE TABLE decls (name TEXT)")
            con.executemany("INSERT INTO decls VALUES (?)", [(str(i),) for i in range(total)])
            con.commit()
            con.close()
            self.assertAuditFails(
                _run_cli_on_copy(extra_args=["--kernel-db", f"grh_readable={db_path}"]),
                "decls table lacks required column(s): in_cone, is_internal",
            )


class TestAuditEditionsScopeInputHardening(unittest.TestCase):
    """CLI/loader hardening: non-object JSON, malformed CSVs, truncated .csv.gz, bad summary shapes."""

    def test_non_object_json_exits_2_instead_of_crashing(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        for bad_flag, payload in (
            ("--editions", "[]"),
            ("--editions", "null"),
            ("--summary", "[]"),
            ("--summary", '"not-an-object"'),
        ):
            with self.subTest(bad_flag=bad_flag, payload=payload), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                paths = {
                    "--editions": root / "editions.json",
                    "--summary": root / "summary.json",
                    "--spec": root / "SPEC.md",
                    "--tracker": root / "tracker.html",
                }
                paths["--editions"].write_text(json.dumps(editions), encoding="utf-8")
                paths["--summary"].write_text(json.dumps(summary), encoding="utf-8")
                paths["--spec"].write_text(spec, encoding="utf-8")
                paths["--tracker"].write_text(tracker, encoding="utf-8")
                paths[bad_flag].write_text(payload, encoding="utf-8")
                argv = [arg for k, v in paths.items() for arg in (k, str(v))]
                out, err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    rc = aes.main(argv)
                self.assertEqual(rc, 2, out.getvalue() + err.getvalue())
                self.assertIn("must contain a JSON object", err.getvalue())

    def test_direct_audit_editions_handles_non_dict_inputs_and_bad_summary_shapes(self) -> None:
        r_ed = aes.audit_editions(["not", "a", "dict"])  # type: ignore[arg-type]
        self.assertFalse(r_ed["ok"])
        self.assertTrue(any("JSON object" in e for e in r_ed["errors"]))

        editions, _, spec, tracker = _load_live_inputs()
        r_sum_list = aes.audit_editions(editions, summary_data=[1, 2], spec_text=spec, tracker_html=tracker)  # type: ignore[arg-type]
        self.assertFalse(r_sum_list["ok"])
        self.assertTrue(any("summary data must be a JSON object" in e for e in r_sum_list["errors"]))

        r_bad_tld = aes.audit_editions(
            editions,
            summary_data={
                "global_totals": None,
                "top_level_directories": [{"dir": "src/a", "files": "not-an-int"}],
            },
            spec_text=spec,
            tracker_html=tracker,
        )
        self.assertFalse(r_bad_tld["ok"])
        self.assertTrue(any("global_totals must be an object" in e for e in r_bad_tld["errors"]))
        self.assertTrue(any("top_level_directories[0]" in e for e in r_bad_tld["errors"]))

    def test_malformed_alpoge_csv_and_truncated_gzip_exit_2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            # 1) Missing required column in directories.csv
            bad_cols = Path(tmp) / "bad_cols"
            bad_cols.mkdir()
            (bad_cols / "directories.csv").write_text("level,dir\n1,src/a\n", encoding="utf-8")
            (bad_cols / "decls.csv").write_text("in_cone,lines\ntrue,1\n", encoding="utf-8")
            (bad_cols / "constants.csv").write_text("in_cone,origin\ntrue,project\n", encoding="utf-8")
            rc, out, err = _run_cli_on_copy(extra_args=["--alpoge-export", str(bad_cols)])
            self.assertEqual(rc, 2, out + err)
            self.assertIn("missing required column", err)

            # 2) Truncated row (missing cell -> None in DictReader) in constants.csv
            trunc_row = Path(tmp) / "trunc_row"
            trunc_row.mkdir()
            (trunc_row / "directories.csv").write_text(
                "level,dir,files,lines,decls_in_cone,lines_in_cone\n1,src/a,1,10,1,5\n",
                encoding="utf-8",
            )
            (trunc_row / "decls.csv").write_text("in_cone,lines\ntrue,5\n", encoding="utf-8")
            (trunc_row / "constants.csv").write_text("in_cone,origin\ntrue\n", encoding="utf-8")
            rc, out, err = _run_cli_on_copy(extra_args=["--alpoge-export", str(trunc_row)])
            self.assertEqual(rc, 2, out + err)
            self.assertIn("missing value for column 'origin'", err)

            # 3) Truncated .csv.gz (EOFError / zlib.error)
            trunc_gz = Path(tmp) / "trunc_gz"
            trunc_gz.mkdir()
            raw_gz = gzip.compress(
                b"level,dir,files,lines,decls_in_cone,lines_in_cone\n1,src/a,1,10,1,5\n"
            )
            (trunc_gz / "directories.csv.gz").write_bytes(raw_gz[:-6])
            (trunc_gz / "decls.csv").write_text("in_cone,lines\ntrue,5\n", encoding="utf-8")
            (trunc_gz / "constants.csv").write_text("in_cone,origin\ntrue,project\n", encoding="utf-8")
            rc, out, err = _run_cli_on_copy(extra_args=["--alpoge-export", str(trunc_gz)])
            self.assertEqual(rc, 2, out + err)
            self.assertIn("corrupt or truncated CSV/gzip input", err)

    def test_comma_only_and_trailing_comma_in_tracker_and_spec_fail_cleanly(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()
        cone_match = aes.TRACKER_CONE_RE.search(tracker)
        self.assertIsNotNone(cone_match)
        assert cone_match is not None

        # 1) Comma-only numbers in tracker caption must not crash with ValueError.
        comma_only_tracker = (
            tracker[: cone_match.start()]
            + "full kernel cone is , constants, of which , come from those libraries"
            + tracker[cone_match.end() :]
        )
        r_comma = aes.audit_editions(editions, summary, spec, comma_only_tracker)
        self.assertFalse(r_comma["ok"])
        self.assertTrue(any("missing the 'full kernel cone is N constants" in e for e in r_comma["errors"]))

        rc, out, err = _run_cli_on_copy(edit_tracker=lambda _: comma_only_tracker)
        self.assertEqual(rc, 1, out + err)

        # 2) Trailing comma on an otherwise matching number must not bypass TRACKER_CONE_RE.
        trailing_comma_tracker = (
            tracker[: cone_match.start("full")]
            + cone_match.group("full")
            + ","
            + tracker[cone_match.end("full") :]
        )
        r_trailing = aes.audit_editions(editions, summary, spec, trailing_comma_tracker)
        self.assertFalse(r_trailing["ok"])
        self.assertTrue(any("missing the 'full kernel cone is N constants" in e for e in r_trailing["errors"]))

        # 3) Comma-only numbers in SPEC.md origin breakdown must return None instead of crashing.
        spec_match = aes.SPEC_ORIGIN_RE.search(spec)
        self.assertIsNotNone(spec_match)
        assert spec_match is not None
        comma_only_spec = (
            spec[: spec_match.start("full_cone")]
            + ","
            + spec[spec_match.end("full_cone") :]
        )
        self.assertIsNone(aes.parse_spec_origin_breakdown(comma_only_spec))
        r_spec = aes.audit_editions(editions, summary, comma_only_spec, tracker)
        self.assertFalse(r_spec["ok"])
        self.assertTrue(
            any("could not parse Section 1 kernel-constant origin breakdown" in e for e in r_spec["errors"]),
            r_spec["errors"],
        )

    def test_negative_cross_repo_pairing_counts_fail_audit(self) -> None:
        editions, summary, spec, tracker = _load_live_inputs()

        # Case 1: negative common_path_modules balanced by inflated *_only_total sums.
        ed_neg_common = copy.deepcopy(editions)
        pair1 = ed_neg_common["cross_repo_pairing"]
        delta = pair1["common_path_modules"] + 10
        pair1["common_path_modules"] = -10
        pair1["grh_only_total"] += delta
        pair1["compact_only_total"] += delta
        r1 = aes.audit_editions(ed_neg_common, summary, spec, tracker)
        self.assertFalse(r1["ok"])
        self.assertTrue(
            any("common_path_modules" in e and "non-negative int" in e for e in r1["errors"]),
            r1["errors"],
        )

        # Case 2: negative references_unplaced_high balanced by inflated references_unplaced_medium.
        ed_neg_ref = copy.deepcopy(editions)
        pair2 = ed_neg_ref["cross_repo_pairing"]
        ref_delta = pair2["references_unplaced_high"] + 10
        pair2["references_unplaced_high"] = -10
        pair2["references_unplaced_medium"] += ref_delta
        r2 = aes.audit_editions(ed_neg_ref, summary, spec, tracker)
        self.assertFalse(r2["ok"])
        self.assertTrue(
            any("references_unplaced_high" in e and "non-negative int" in e for e in r2["errors"]),
            r2["errors"],
        )


if __name__ == "__main__":
    unittest.main()

"""Small regression tests with altered, in-memory copies of the reports.
Does not run Lean or modify any records. From the proof root:
  python3 -B checkpoint/replay/test_evidence.py
"""
from contextlib import redirect_stdout
from io import StringIO
import unittest

import check_record as r


def altered(s, a, b):
    if a not in s:
        raise RuntimeError("missing test input: " + a)
    return s.replace(a, b, 1)


class Reports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.goal = r.read(r.CK/"final-goal.log")
        cls.audit = r.read(r.ROOT/"logs/lean-audit.log")
        cls.trace = r.read(r.CK/"final-trace.log")
        cls.similar = r.read(r.CK/"final-similar.log")
        cls.paths = r.read(r.HERE/"paths-apple.log")
        cls.statement = r.read(r.HERE/"statement-apple.log")
        cls.leaves = r.read(r.HERE/"leaf-apple.log")
        cls.axioms = r.read(r.HERE/"axioms-apple.log")
        cls.join = r.read(r.HERE/"join-apple.log")
        manifest = r.parse_manifest((r.CK/"sources.sha256").read_bytes())
        cls.nodes,cls.empty,cls.stats = r.graph_from_files(manifest)
        # The same readers must succeed on the real reports.
        with redirect_stdout(StringIO()):
            r.reports(cls.goal,cls.audit,cls.trace,cls.similar)
            r.coverage(cls.nodes,cls.empty)
            r.check_paths(cls.paths)
            r.statement(cls.statement)
            r.check_trees(cls.leaves,cls.stats)
            r.check_graph(cls.axioms,cls.nodes,cls.empty,cls.trace)
            r.check_join(cls.join)

    def test_other_polygon(self):
        bad = self.goal.replace("Hepta.Five 7","Hepta.Five 8")
        with self.assertRaises(ValueError):
            r.reports(bad,self.audit,self.trace,self.similar)

    def test_unexpected_axiom(self):
        bad = altered(self.goal, "Quot.sound]", "Quot.sound, ExtraClaim]")
        with self.assertRaises(SystemExit):
            r.reports(bad,self.audit,self.trace,self.similar)

    def test_missing_axiom_report(self):
        bad = self.audit.split("\n",1)[1]
        with self.assertRaises(ValueError):
            r.reports(self.goal,bad,self.trace,self.similar)

    def test_old_condition_in_proof(self):
        bad = altered(self.trace, "Absent Hepta.Offset.Verified", "Reached Hepta.Offset.Verified")
        with self.assertRaises(ValueError):
            r.reports(self.goal,self.audit,bad,self.similar)

    def test_missing_angular_range(self):
        graph = dict(self.nodes)
        graph[r.TOP] = graph[r.TOP][:-1]
        with self.assertRaises(ValueError):
            r.coverage(graph,self.empty)

    def test_missing_sector_path(self):
        bad = "\n".join(s for s in self.paths.splitlines() if " Hepta.Offset.Dual.S10.done " not in s)
        with self.assertRaises(ValueError):
            r.check_paths(bad)

    def test_disagreeing_private_declarations(self):
        bad = altered(self.axioms, "identical=true", "identical=false")
        with self.assertRaises(ValueError):
            r.check_graph(bad,self.nodes,self.empty,self.trace)

    def test_lost_leaf(self):
        bad = altered(self.leaves, ",38387,", ",38386,")
        with self.assertRaises(ValueError):
            r.check_trees(bad,self.stats)

    def test_missing_join_argument(self):
        with self.assertRaises(ValueError):
            r.check_join(altered(self.join, "23 arguments", "22 arguments"))

    def test_non_discriminating_statement(self):
        with self.assertRaises(ValueError):
            r.statement(altered(self.statement, "k=4 ? false", "k=4 ? true"))

    def test_example_tables(self):
        doc=(r.HERE/"角带六样例.md").read_text(encoding="utf-8")
        log=r.read(r.HERE/"leafrows.log")
        r.check_rows(log,doc)
        for n in ["2324528607232", "2969054235", "9902921705441769820160",
                  "990292164387080708694016","-74655831096760742557728768"]:
            with self.subTest(n=n), self.assertRaises(ValueError):
                r.check_rows(log,altered(doc,n,"?"))

    def test_example_axioms(self):
        doc=(r.HERE/"角带六样例.md").read_text(encoding="utf-8")
        log=r.read(r.HERE/"leafrows.log")
        r.check_rows(log,doc)
        with self.assertRaises(ValueError):
            r.check_rows(altered(log,"endpoint_readback","wrong_name"),doc)

    def test_phase_row(self):
        log=r.read(r.HERE/"angles42.log")
        with redirect_stdout(StringIO()):
            r.angular_tables(log)
        with self.assertRaises(ValueError):
            r.angular_tables(altered(log,"(9, (1, 2, 0))","(9, (1, 2, 1))"))

    def test_rank_distributions(self):
        early,late=[r.read(r.HERE/("rank"+n+".log")) for n in ["28","42"]]
        with redirect_stdout(StringIO()):
            r.rank_records(early,late)
        with self.assertRaises(ValueError):
            r.rank_records(altered(early,"3 4 12","3 5 12"),late)
        with self.assertRaises(ValueError):
            r.rank_records(early,altered(late,"Nullity 7: 2","Nullity 7: 0"))

    def test_replay_evidence(self):
        n = r.SECTORS[0]
        good = f"replaying {n} with --fresh\n1.0 elapsed, 0.9 user, 800 KiB RSS, exit 0\n"
        r.branch(good,n)
        for record in (good.replace(" with --fresh",""),good.replace("exit 0","exit 1"),
                       good.splitlines()[0],good+good):
            with self.subTest(record=record), self.assertRaises(ValueError):
                r.branch(record,n)


class Batches(unittest.TestCase):
    n=r.SECTORS[0]
    t="2026-12-28T11:53:55+00:00"
    end=f"{t} end {n} seconds 8305.8 exit 0"
    header=f"2026-12-28T09:29:43+00:00"
    summary=f"{header} begin {n}\n{end}\n{t} successful 1\n"
    report=f"{header} leanchecker -v --fresh {n}\nreplaying {n} with --fresh\n{end}\n"

    def test_omitted_or_duplicate(self):
        r.batch(self.summary,{self.n:self.report})
        rows=self.summary.splitlines(keepends=True)
        for s in (rows[0]+rows[2],rows[1]+rows[2],rows[0]+self.summary,
                  rows[0]+rows[1]+rows[1]+rows[2],rows[1]+rows[0]+rows[2],
                  altered(self.summary,"successful 1","successful 2")):
            with self.subTest(summary=s),self.assertRaises(ValueError):
                r.batch(s,{self.n:self.report})

    def test_child_changed(self):
        for s in (altered(self.report,"8305.8","8305.9"),altered(self.report,"--fresh ",""),
                  altered(self.report,"exit 0","exit -9"),self.report+"exit -9\n"):
            with self.subTest(report=s),self.assertRaises(ValueError):
                r.batch(self.summary,{self.n:s})

    def test_mixed_modes(self):
        ordinary=self.report.replace("--fresh ","").replace(" with --fresh","")
        r.batch(self.summary,{self.n:ordinary},top=True)
        with self.assertRaises(ValueError):
            r.batch(self.summary,{self.n:ordinary})


class ReaderIndex(unittest.TestCase):
    def test_wrong_definition_line(self):
        text=r.check_refs.INDEX.read_text(encoding="utf-8")
        r.check_refs.check(text)
        with self.assertRaises(ValueError):
            r.check_refs.check(text.replace("DualAll · 60","DualAll · 1").replace("DualAll.lean#L60","DualAll.lean#L1"))

    def test_wrong_dependencies(self):
        log=r.check_refs.REPORT.read_text(encoding="utf-8")
        r.check_refs.check(report=log)
        with self.assertRaises(ValueError):
            r.check_refs.check(report=altered(log,"Hepta.Jet.leading","Hepta.Jet.lead"))


class Gap(unittest.TestCase):
    source=r.proof_tables.source("GapProof")

    def rerun(self,a,b):
        trees=r.proof_tables.parse_gap(altered(self.source,a,b))
        with self.assertRaises(ValueError):
            r.proof_tables.gap_run(trees)

    def test_gap_example(self):
        log=r.read(r.HERE/"gap-example.log")
        r.check_gap_example(log)
        with self.assertRaises(ValueError):
            r.check_gap_example(altered(log,"Review.Gap.refuses","Review.Gap.checked"))

    def test_lookup_path(self):
        log=r.read(r.HERE/"table-paths.log")
        r.table_paths(log)
        with self.assertRaises(ValueError):
            r.table_paths(altered(log,"Hepta.RotBound.lookup Hepta.RotBound.test5",
                                  "Hepta.RotBound.checked Hepta.RotBound.test5"))

    def test_equal_arm(self):
        self.rerun("(.collide 1 2 0)","(.collide 1 2 2)")

    def test_bad_nonnegative_weight(self):
        self.rerun("(.deny [(1,1),(15,2),(0,1)])","(.deny [(1,1),(15,3),(0,1)])")

    def test_one_sided_bound(self):
        self.rerun("(.ban ⟨-1,-2⟩ (-1) 14 ","(.ban ⟨-1,-2⟩ (-1) 15 ")

    def test_skipped_literal(self):
        self.rerun("(.deny [])","(.deny [(0,1)])")

    def test_gap_parser(self):
        bad=altered(self.source,"(.collide 1 2 0)","(.collide 1 2 0!)")
        with self.assertRaises(ValueError):
            r.proof_tables.parse_gap(bad)


if __name__ == "__main__":
    unittest.main(verbosity=2)


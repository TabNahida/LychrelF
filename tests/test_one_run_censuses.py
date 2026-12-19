"""Checks for enlarged prime-period languages, transport and search coverage."""
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from scripts import certify_lifted_one_overflow as lift
from scripts import certify_one_overflow as one
from scripts import certify_period_four as four
from scripts import certify_period_seven as seven
from scripts import verify_one_overflow as one_check
from scripts import verify_one_overflow_congruence as congruence
from scripts import verify_one_run_transport as transport
from scripts.certify_lifted_languages import audit as review_graph
from scripts.lifted_languages import expand, load
from scripts.lifted_orbit import constructor, generate
from scripts.one_run_catalog import catalogue
from scripts.period_three_word import period_three_word
from scripts.verify_lifted_orbit import audit as review_code

ROOT = Path(__file__).resolve().parents[1]


def report(name):
    return json.loads((ROOT/f"results/{name}.json").read_text())


class CensusTests(unittest.TestCase):
    def test_one_overflow_all_periods(self):
        actual = {(b,len(s)):ds for b,s,ds in one.cases()}
        expected = defaultdict(list)
        for key,d in one_check.expected():
            expected[key].append(d)
        self.assertEqual(actual, {k:sorted(ds) for k,ds in expected.items()})
        self.assertEqual((len(actual),sum(map(len,actual.values()))), (34371,128554))
        data = report("one_overflow_census")
        data["rows"] = [r for r in data["rows"][:-1] if not any(r[6:])]
        with self.assertRaises(ValueError):
            one_check.verify(data)

    def test_4501_from_the_displayed_word(self):
        f = catalogue()[4501].shortened()
        self.assertEqual(f.word(), (35,3934,1457,3456,2966,1476,2942,1535,
                                    1535,2942,1475,2965,3457,1457,3933,35))
        for k in (0,1,2,13,94):
            self.assertEqual(f.word(k)[8:8+k],(1500,)*k)
            words = list(f.phases(k))
            self.assertEqual(len(words),8)
            self.assertTrue(all(x[:4]!=x[::-1][:4] for x in words))
        with self.assertRaises(ValueError):
            catalogue()[13].shortened()

    def test_all_selected_bases(self):
        selected = catalogue()
        self.assertEqual((len(selected), sum(b%2 for b in selected)), (200,68))
        self.assertEqual(Counter(len(f.schedule) for f in selected.values()),
                         {3:148,4:30,5:12,6:6,7:1,8:2,10:1})
        self.assertEqual(min(b for b in selected if b%2), 13)
        self.assertTrue(all(f.seed[0]==1 for f in selected.values()))

    def test_second_congruence(self):
        data = congruence.verify()
        self.assertEqual(json.loads(json.dumps(data)), report("one_overflow_congruence"))
        self.assertEqual(sum(data["neutral_by_phase"].values()),2)
        for p in (3,5,7):
            B = 2**p-1
            for start,size in [(1,B),(2*B+1,5),(3*B+2,3*B+2)]:
                n = sum((j*k-4*(j//2))%B==0
                        for k in range(start,start+size) for j in range(1,B))
                self.assertEqual(lift.candidates(p,start,start+size-1),n)
        bad = report("period_three_languages")[1]
        bad["arcs"][1][2] += 2
        with self.assertRaises(ValueError):
            congruence.graph(bad)

    def test_lifted_coverage_and_mutations(self):
        data = report("lifted_one_overflow")
        self.assertEqual(data["sources"], {p.name:sha256(p.read_bytes()).hexdigest()
                                           for p in lift.ENGINES})
        for job,row in zip(lift.ranges(),data["blocks"],strict=True):
            self.assertEqual((*job,lift.candidates(*job)), tuple(row[k] for k in
                             ("period","first","last","targets")))
        for p,limit in lift.LIMITS.items():
            parts = [x for x in data["blocks"] if x["period"]==p]
            self.assertEqual(parts[0]["first"],1)
            self.assertEqual(parts[-1]["last"],(limit-1)//(2**p-1)**2)
            self.assertTrue(all(x["last"]+1==y["first"] for x,y in zip(parts,parts[1:])))
        job = (3,80,80)
        row = next(r for r in data["witnesses"] if r["base"]==3921)
        header = f"range 3 80 80 {lift.candidates(*job)}"
        s = "witness 3921 5 2800 16 "+" ".join(map(str,row["seed"]))+"\n"+header+" 32 31 1"
        d = "found 3921 2800 16\n"+header+" 77 1"
        self.assertEqual(lift.compare(job,s,d)[1],[row])
        for bad in (d.splitlines()[0],d.replace("2800 16","2800 15")):
            with self.assertRaises(ValueError):
                lift.compare(job,s,bad)

    def test_period_four_coverage_by_direct_gcd(self):
        paired = {(b,d) for j in range(4) for b,d in four.paired(j)}
        single = dict(four.single())
        actual = set()
        for n in range(3,four.LIMIT):
            m = gcd(n,15)
            ds = [d for d in range(n//m,n,n//m) if d%m==0]
            self.assertEqual(single.get(n+1,[]),ds)
            actual.update((n+1,d) for d in ds if d<4*d%n and 3*d%n)
        self.assertEqual(paired,actual)
        data = report("period_four_census")
        self.assertEqual(data["sources"],{p.name:sha256(p.read_bytes()).hexdigest()
                                          for p in four.SOURCES})
        self.assertEqual({(r[0],r[1]) for r in data["paired"]},paired)
        self.assertEqual([(r[0],len(r)-5) for r in data["single"]],
                         [(b,len(ds)) for b,ds in single.items()])
        hits = Counter(s["schedule"] for s in data["witnesses"])
        self.assertEqual(hits,{"0001":5,"0101":25})
        self.assertEqual({(s["base"],s["digit"],s["width"]) for s in data["witnesses"]
                          if s["schedule"]=="0101"},
                         {(b,d,w) for b,d,w,v,u in data["paired"] if w})

    def test_period_seven_coverage(self):
        data = report("period_seven")
        seven.verify(data)
        self.assertEqual((data["minimum"], data["cases"]), (5348360272,994797))
        for w in seven.schedules():
            end = 0
            for a,lo,hi,*_ in data["blocks"]:
                if a==w:
                    self.assertEqual(lo,end+1)
                    end = hi
            self.assertEqual(end,331599)
        data["blocks"].pop()
        with self.assertRaises(ValueError):
            seven.verify(data)

    @unittest.skipUnless(shutil.which("g++"), "C++20 compiler required")
    def test_seven_step_local_transitions(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp)/"compare"
            subprocess.run(["g++","-std=c++20","-O3",ROOT/"tests/check_period_seven_layers.cpp",
                            "-o",exe],check=True)
            out = subprocess.check_output([exe],text=True).strip()
            self.assertEqual(out,"130066 inward cuts, 130311 outputs, 53056 outward cuts, 79635 outputs")


class LanguageTests(unittest.TestCase):
    def test_transport(self):
        records = report("one_run_transport")
        self.assertEqual(records["nonzero_residues"], [197,44426])
        entries = catalogue()
        for r in records["rows"]:
            if r["defects"] or r["period"]>=7:
                self.assertEqual(transport.transport(entries[r["base"]]),r)
        for k in (0,1,7):
            for b in (9213,60277890):
                self.assertEqual(tuple(period_three_word(b,k)), entries[b].shortened().word(k))
                self.assertEqual(tuple(period_three_word(b,k,short=False)), entries[b].word(k))

    def test_code_choices(self):
        self.assertEqual(len(report("lifted_orbit_codes")["codes"]),50)
        for b,l in ((608818487,36),(5348360272,4708)):
            gen = constructor(load(b))
            self.assertEqual(len(gen.family("").word()),l)
            self.assertNotEqual(gen.family("01").word(),gen.family("10").word())
            self.assertEqual(len(gen.family("01").word()),len(gen.family("10").word()))
        g = constructor(load(608818487))
        self.assertEqual(len(g.family("010", True).word(5)),36+2*66+68+5)
        self.assertEqual(generate(608818487,"010",5),g.family("010").word(5))
        with self.assertRaises(ValueError):
            generate(608818487,"012")
        with self.assertRaises(ValueError):
            constructor(load(9213))

    def test_exact_small_exponential_graph(self):
        row = load(608818487)
        seed = next(r for r in report("lifted_one_overflow")["witnesses"]
                    if r["base"]==row["base"])
        self.assertEqual(review_graph(row,seed,{})["kind"],"exponential")
        self.assertEqual(review_code(row)["turns"],[33,34])
        graph, end = expand(row)
        self.assertEqual((len(graph),end),(38,35))
        for v in (36,35):
            self.assertEqual(set(graph[v].values()),{35,30})
        u = 0
        for _ in range(18):
            u, = graph[u].values()
        self.assertEqual(u,36)
        u = 30
        for _ in range(32):
            u, = graph[u].values()
        self.assertEqual(u,36)
        bad = deepcopy(row)
        bad["cuts"].pop()
        with self.assertRaises((ValueError,KeyError)):
            review_graph(bad,seed,{})


if __name__ == "__main__":
    unittest.main()

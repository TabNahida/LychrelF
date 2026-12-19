"""Check full boundary domains, arbitrary splits, and modular return tables."""
import gzip,json
from pathlib import Path
import unittest
from lychrelf.compatible_center_returns import step,radial,query,realize,return_target
from scripts.validate_compatible_center_returns import literal,digits,number,verify

ROOT=Path(__file__).resolve().parents[1]


class CompatibleCenterReturnTests(unittest.TestCase):
    def test_branch_union_strictly_enlarges_domain(self):
        self.assertEqual(step(0,0,0),(12,1))
        self.assertIsNone(step(0,0,0,True))
        self.assertIsNone(step(0,0,1))

    def test_integer_against_literal_digit_arrays(self):
        for p in (0,1):
            for n in range(4):
                for code in range(51**(n//2)*26**(n%2)):
                    word=digits(code,n)
                    for narrow in (False,True):
                        result=literal(word,p,narrow)
                        expected=None if result is None else (number(result),len(result))
                        self.assertEqual(step(number(word),n,p,narrow),expected)

    def test_independent_certificate_without_file_bindings(self):
        data=json.loads(gzip.decompress((ROOT/'results/compatible_center_returns_certificate.json.gz').read_bytes()))
        result=verify(data,False)
        self.assertEqual(result['complete_radial_sources'],8010)
        self.assertTrue(result['all_four_phase_overflow_cases_checked'])

    def test_both_query_modes_retain_terminal_bit(self):
        broad=query(3,timeout_ms=1)
        narrow=query(3,timeout_ms=1,require_second_overflow=True)
        self.assertIn('e_0_final',broad['smt2'])
        self.assertNotIn('e_0_final',narrow['smt2'])
        self.assertNotEqual(broad['query_digest'],narrow['query_digest'])

    def test_radial_round_trip_and_failed_short_return(self):
        for pairs,middle in (((0,50,19),None),((7,26),12),((),0),((),None)):
            self.assertEqual(radial(*realize(pairs,middle)),(pairs,middle))
        self.assertIsNone(return_target(0,0))

    def test_invalid_inputs(self):
        for args in ((0,-1),(26,1),(0,0,2)):
            with self.assertRaises(ValueError):step(*args)
        with self.assertRaises(ValueError):query(-1)
        with self.assertRaises(ValueError):return_target(0,0,0)


if __name__=='__main__':unittest.main()

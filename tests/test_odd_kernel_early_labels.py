"""Exact early-event containment for complete small K3 parameter sets."""
import unittest

from lychrelf.auxiliary_stationary_rays import q_step, radial_prefix
from lychrelf.odd_kernel_early_labels import early_labels


class EarlyLabelTests(unittest.TestCase):
    def test_complete_small_kernel_events(self):
        for m in range(1, 82, 2):
            base = 2*m+1
            failures = {h:set() for h in range(1, 10)}
            heads = {h:set() for h in range(1, 10)}
            for label in range(1, 2*m, 2):
                state = (2*label*(base+1)+1, 3)
                for step in range(1, 10):
                    image = q_step(*state, base)
                    if image is None:
                        for h in range(step, 10):
                            failures[h].add(label)
                        break
                    state = image
                    if radial_prefix(*state, base, 1) == [base-3]:
                        for h in range(step, 10):
                            heads[h].add(label)
            for h in range(1, 10):
                self.assertLessEqual(failures[h], set(early_labels(base,h,'failure')))
                self.assertLessEqual(heads[h], set(early_labels(base,h,'head')))
            if m == 17:
                self.assertIn(3,heads[2])

    def test_exact_cardinality_uniqueness_and_nesting(self):
        for m in (1, 3, 9, 73, 257, 1753, 8*10**30+1):
            base = 2*m+1
            for event in ('failure', 'head'):
                previous = set()
                for horizon in range(1, 11):
                    candidates = early_labels(base,horizon,event)
                    labels = list(candidates)
                    self.assertEqual(len(labels), candidates.count)
                    self.assertEqual(len(set(labels)), len(labels))
                    self.assertTrue(all(1 <= t <= 2*m-1 and t % 2 for t in labels))
                    self.assertLessEqual(previous, set(labels))
                    previous = set(labels)

    def test_candidates_are_not_sufficient(self):
        base = 11
        candidates = set(early_labels(base,2,'failure'))
        self.assertEqual(candidates,{base-2})
        failed = set()
        for label in candidates:
            state = (2*label*(base+1)+1,3)
            state = q_step(*state,base)
            if q_step(*state,base) is None:
                failed.add(label)
        self.assertEqual(failed,set())
        self.assertNotEqual(candidates,failed)

    def test_huge_horizon_saturation_without_huge_power(self):
        result = early_labels(19,10**100,'failure')
        self.assertEqual(result.count,9)
        self.assertEqual(set(result),set(range(1,18,2)))

    def test_invalid_inputs(self):
        for args in ((True,1),(5,1),(19,0),(19,True),(19,1,'edge')):
            with self.assertRaises(ValueError):
                early_labels(*args)


if __name__ == '__main__':
    unittest.main()

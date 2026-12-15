import unittest

from .coin_race import breakdown, marker, trial
from .ternary_race import rounds, triplet


class OneBitTests(unittest.TestCase):
    def test_markers(self):
        for bit,v in [(False,19),(True,27)]:
            self.assertEqual(marker(bit),tuple(d=="1" for d in bin(v)[2:]))
        with self.assertRaises(ValueError):
            marker(2)

    def test_costs(self):
        a = breakdown(131072,0)
        self.assertEqual(a["front"],157274050)
        self.assertEqual(a["saved"],1054329)
        self.assertEqual(a["guard_hit"],9814250)
        self.assertEqual(breakdown(131073,2)["front"],161468380)

    def test_paths(self):
        self.assertEqual(trial(triplet(65536)),("three terms",4456466))
        self.assertEqual(trial(triplet(65536),True),("three terms",4456466))
        # This three-term input has unequal gaps, so it must reach the next stage.
        self.assertEqual(trial((1<<131072)+(1<<65000)+1)[0],"continue")
        n = (1<<131071)+1
        self.assertEqual(trial(n),("continue",157274050))
        self.assertEqual(trial(n,True),("same frame",9814250))

    def test_budget_at_boundaries(self):
        for k in (16384,32768,100000):
            for b in (8*k,8*k+1,9*k-2,9*k-1,9*k,15*k,16*k,512*k+39,10**9):
                for j in (0,1,rounds(b)):
                    a = breakdown(b,j,k)
                    self.assertLess(a["retry_cap"],a["limit"])
        with self.assertRaises(ValueError):
            breakdown(131072,3)


if __name__ == "__main__":
    unittest.main()

/-
The three empirical OEIS claims for every atom of the indicated kind
in the occupied triangular bilayers. The statements for the three
specific OEIS program roots are a403005, a403066 and a403291.
-/
import DiamondCrystal
import DiamondSeries

set_option autoImplicit false

namespace DiamondNet
open PowerSeries

theorem a403005_full (a : Crystal abac) (ha : hexLayer abac a.val.k)
    (n : ℕ) (hn : 11 ≤ n) :
    (crystalCoord a n : ℤ) =
      2*crystalCoord a (n-1) - crystalCoord a (n-2) +
        crystalCoord a (n-8) - 2*crystalCoord a (n-9) + crystalCoord a (n-10) := by
  simpa only [a403005_crystal a ha] using a403005 n hn

theorem a403066_full (a : Crystal abcacb) (ha : hexLayer abcacb a.val.k)
    (n : ℕ) (hn : 15 ≤ n) :
    (crystalCoord a n : ℤ) =
      2*crystalCoord a (n-1) - crystalCoord a (n-2) +
        crystalCoord a (n-12) - 2*crystalCoord a (n-13) + crystalCoord a (n-14) := by
  simpa only [a403066_crystal a ha] using a403066 n hn

theorem a403291_full (a : Crystal abcacb) (ha : cubicByHex abcacb a.val.k a.val.top) :
    (PowerSeries.mk fun n => (crystalCoord a n : ℤ)) =
      (1 + 2*X + 5*X^2 + 5*X^3 + 5*X^4 + 5*X^5 + 7*X^6 +
        3*X^7 + 7*X^8 + 5*X^9 + 5*X^10 + 5*X^11 + 5*X^12 + 2*X^13 + X^14) *
        invOfUnit ((1-X)^2 * (1-X^12)) 1 := by
  simp only [a403291_crystal a ha]
  exact a403291

end DiamondNet

import RaceRatioScan

/-! 只对恢复的 q 使用短商或单类格，n 直接走标量门。 -/
namespace BitRace.Ratio
open BitRace.LatticeEnd
variable {p q n a K j s b h J : ℕ}

theorem oneGrid (big : 1<q) (odd : Odd q) (small : q<2^b) (hh : 0<h)
    (cover : b≤J*h) (z : ZMod q) (neg : z^(2^a)= -1)
    (pack : ∀ j<J, j*h<b → Packet q (2^(a+1)) s b h j 1) : q.Prime := by
  have cp := (Nat.coprime_two_right.mpr odd).pow_right (a+1)
  by_contra bad
  let l := q.minFac
  have pr : l.Prime := Nat.minFac_prime big.ne'
  have dv : l ∣ q := Nat.minFac_dvd q
  have lt : l<q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv)
    (fun eq => bad (eq ▸ pr))
  exact noDivisor small cp hh cover pack pr.one_lt lt
    (BitRace.Thirteen.auxiliary odd z neg l dv) dv

theorem gridGate (big : 1<q) (odd : Odd q) (small : q<2^b) (hh : 0<h)
    (cover : b≤J*h) (z : ZMod q) (neg : z^(2^a)= -1)
    (pack : ∀ j<J, j*h<b → Packet q (2^(a+1)) s b h j 1)
    (hp : 0<p) (le : p≤q) (eq : n=1+2*p*q)
    (w : ZMod n) (top : w^q=1) (diff : w≠1) : n.Prime :=
  scalar (oneGrid big odd small hh cover z neg pack) odd hp le eq w top diff

theorem shortGate (big : 1<q) (odd : Odd q) (hp : 1<2^j)
    (pk : q=1+2^j*K) (lt : K<2^j*(2^j-1))
    (z : ZMod q) (ok : z^(2^j/2)= -1)
    (empty : ∀ a b : ℕ, 1≤a → 1≤b → K%2^j=a+b → K/2^j=a*b → False)
    (pos : 0<p) (le : p≤q) (eq : n=1+2*p*q)
    (w : ZMod n) (top : w^q=1) (diff : w≠1) : n.Prime :=
  scalar (BitRace.Fold.primeShort big hp pk lt z ok empty) odd pos le eq w top diff

theorem twoSizes {g : ℕ} (lo : 2^(b-1)≤q) (small : n<2^g)
    (bpos : 2≤b) (shape : 2*q^2<3*n) : 2*b≤g+3 := by
  by_contra! no
  have t : 2^(g+2)≤q^2 := by
    calc
      _ ≤ 2^((b-1)*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^(b-1))^2 := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left lo _
  rw [pow_add] at t
  norm_num at t
  omega

-- s=8，D=17，J=128。右端 2sD·a，左端上估 D 的幂。
theorem seventeen (large : 256≤b) (step : 128*h≤b+127) (margin : 25*a≥7*b) :
    17*5+8*17+72*(b+h)<272*a := by omega

theorem explicit (large : 256≤b) (step : 128*h≤b+127) (margin : 25*a≥7*b) :
    17^17*2^136*(2^(b+h))^72 < (2^a)^272 := by
  calc
    _ < 2^(17*5+8*17+72*(b+h)) := by
      rw [pow_add 2 (17*5+8*17),mul_comm 72 (b+h),pow_mul 2 (b+h)]
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ _ := by
      rw [←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega

end BitRace.Ratio

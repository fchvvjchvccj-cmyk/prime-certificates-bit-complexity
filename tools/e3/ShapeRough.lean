import tools.e3.ShapeTriple

/-! 三项族的真因子界。任何素因子都大于间距的固定比例。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

theorem order_bound (hp : p.Prime) (ne : p ≠ 3) (odd : Odd (rep h 3))
    (hh : 0 < h) (pow : 3^k ∣ h) (dv : p ∣ rep h 3) : 3^(k+1) ∣ p-1 := by
  have cp := Nat.Coprime.of_dvd_right dv (Nat.coprime_two_left.mpr odd)
  let d := orderOf (2 : ZMod p)
  have spec (j : ℕ) : d ∣ j ↔ 2^j ≡ 1 [MOD p] := by
    unfold d
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one]
  have bound := (spec (p-1)).mpr (Nat.ModEq.pow_card_sub_one_eq_one hp cp)
  have cycle : d ∣ h * 3 := by
    rw [spec,← one (hh) 3]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ (2^(h)-1)*rep (h) 3+1)).mpr
      (by rw [Nat.add_sub_cancel];exact dv.trans (dvd_mul_left _ _))).symm
  have no : ¬ d ∣ h := by
    intro e
    have he := (spec _).mp e
    have q : rep h 3 ≡ 3 [MOD p] := by
      rw [expands]
      exact (he.mul (he.add_right 1)).add_right 1
    have pd : p ∣ 3 := (q.dvd_iff dvd_rfl).mp dv
    exact ne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp pd)
  obtain ⟨z,e⟩ := cycle
  have cop : Nat.Coprime 3 z := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rintro ⟨w,rfl⟩
    apply no
    refine ⟨w,Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) ?_⟩
    rw [e];ring)
  have sys : 3^(k+1) ∣ d*z := by
    rw [← e,pow_succ]
    exact Nat.mul_dvd_mul pow dvd_rfl
  exact ((cop.pow_left _).dvd_of_dvd_mul_right sys).trans bound

theorem rough (k : ℕ) (hp : p.Prime) (dv : p ∣ triple k) :
    3^(k+3) ∣ p-1 := by
  have ne : p ≠ 3 := by
    intro eq
    have he : 2^(gap k)+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
      (eq.symm ▸ (dvd_mul_left 3 _).trans (period k))
    have q : triple k ≡ 1 [MOD p] := by
      rw [triple,expands]
      simpa using (he.mul_left (2^(gap k))).add_right 1
    have := (q.dvd_iff dvd_rfl).mp dv
    exact hp.not_dvd_one this
  exact order_bound (k:=k+2) hp ne (triple_odd k) (by have := room k;omega : 0 < gap k)
    (dvd_mul_left _ _) dv

theorem avoids (k : ℕ) (hx : 0 < x) (le : x ≤ 3^(k+3)) : x.Coprime (triple k) := by
  apply Nat.coprime_of_dvd
  intro q pr dv qn
  have := Nat.le_of_dvd (by have := pr.one_lt;omega : 0 < q-1) (rough k pr qn)
  have := Nat.le_of_dvd hx dv
  omega

theorem pretends (k : ℕ) :
    let h := gap k
    let u := 2^h+1
    Odd u ∧ triple k-1=u*2^h ∧ 2^u ≡ 1 [MOD triple k] := by
  refine ⟨?_,?_,passes k⟩
  · obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show gap k ≠ 0 by have := room k;omega)
    rw [e,pow_succ'];exact ⟨_,rfl⟩
  · rw [triple,expands,Nat.add_sub_cancel,mul_comm]

end BitRace.Replay.Composite.ShapeTest

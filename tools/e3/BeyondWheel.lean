import tools.e3.BeyondSeed

/-! 同时避开输入试除和间距试除。间距只允许留下 2、3。 -/
namespace BitRace.Replay.Composite.ShapeTest.Beyond

open Stride Early
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop.Growing
variable {n p m b r s x h k : ℕ}


theorem odd_rep (pos : 0 < h) : Odd (rep h 3) := by
  obtain ⟨u,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [expands,e,pow_succ',mul_assoc]
  exact ⟨_,rfl⟩

theorem factor (k : ℕ) : coeff k ∣ rep (3^k*2) 3 := by
  rw [expands,pow_mul,← base]
  refine ⟨base k ^ 2 + base k + 1,?_⟩
  have a := sum k
  have e := congrArg (fun x => x*(base k ^ 2 + base k + 1)) a
  nlinarith

theorem evade (k : ℕ) (hp : p.Prime) (lo : p ≤ 3^(k+1)) (dv : p ∣ coeff k) : p = 3 := by
  by_contra ne
  have pos : 0 < 3^k*2 := by positivity
  have e := order_bound hp ne (odd_rep pos) pos (dvd_mul_right _ _) (dv.trans (factor k))
  have := Nat.le_of_dvd (by have := hp.one_lt;omega : 0 < p-1) e
  omega

theorem composite (k : ℕ) (hk : 1 ≤ k) : ¬ (number k).Prime := by
  intro prime
  have pos : 0 < width k := by have := growth k;omega
  have high : 8 ≤ base k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) hk : 3^1 ≤ 3^k)
  have big : 3 < coeff k := by nlinarith [sum k]
  obtain ⟨j,e⟩ := (once k).1
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  have d : q ∣ coeff k := e.symm ▸ dv.trans (dvd_mul_left j 3)
  have a : q = 3 := restriction pos (by decide : 1 < 3) prime pr
    (dvd_mul_of_dvd_left (d.trans (dvd_mul_left _ _ : coeff k ∣ width k)) _)
  subst q
  apply (once k).2
  rw [e]
  exact Nat.mul_dvd_mul (dvd_refl 3) dv

theorem clean (k : ℕ) (hx : 0 < x) (le : x ≤ 3^(k+1)) : x.Coprime (number k) := by
  apply Nat.coprime_of_dvd
  intro q pr dv qn
  have pos : 0 < width k := by have := growth k;omega
  have ne : q ≠ 3 := by
    intro eq
    have he : 2^(width k)+1 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
      (eq.symm ▸ (dvd_mul_left 3 _).trans (total k))
    have e : number k ≡ 1 [MOD q] := by
      rw [number,expands]
      simpa using (he.mul_left (2^(width k))).add_right 1
    exact pr.not_dvd_one ((e.dvd_iff dvd_rfl).mp qn)
  have e := order_bound (k:=k) pr ne (odd_rep pos) pos (dvd_mul_right _ _) qn
  have := Nat.le_of_dvd (by have := pr.one_lt;omega : 0 < q-1) e
  have := Nat.le_of_dvd hx dv
  omega

theorem avoids_length (k : ℕ) (hx : 1 < x) (le : x ≤ 3^(k+1)) (cop : x.Coprime 6) :
    ¬ x ∣ (number k).size-1 := by
  rw [bits,Nat.add_sub_cancel,width]
  intro dv
  have a := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop
  have b := Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cop
  have d := (b.pow_right k).dvd_of_dvd_mul_left (a.dvd_of_dvd_mul_left dv)
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd hx.ne'
  have e := evade k pr ((Nat.le_of_dvd (by omega : 0 < x) pd).trans le) (pd.trans d)
  subst p
  exact Nat.prime_three.coprime_iff_not_dvd.mp b.symm pd

end BitRace.Replay.Composite.ShapeTest.Beyond

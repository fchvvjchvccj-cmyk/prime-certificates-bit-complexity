import LucasSparseWalk

/-! 零项会迫使固定系数平方被一个很大的七幂整除。 -/
namespace LucasSparseGuard
open LucasSparseWalk
variable {A d x t P : ℤ} {j l : ℕ}

theorem congr (A d x : ℤ) (i : ℕ) :
    term A d x i ≡ term A 0 1 i*x [ZMOD d] := by
  induction i using Nat.twoStepInduction with
  | zero => simp [term,Int.modEq_iff_dvd]
  | one => simp [term]
  | more k h g =>
    rw [term,term,sub_mul,mul_assoc,mul_assoc]
    exact (h.mul_left 3).sub (g.mul_left A)

theorem move (e : A ≡ -197 [ZMOD P]) (i : ℕ) :
    term A 0 1 i ≡ term (-197) 0 1 i [ZMOD P] := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h g =>
    rw [term,term];exact (h.mul_left 3).sub (e.mul g)

theorem force {v : ℤ} (ht : 1≤ |t|) (cap : 7^l* |t|≤2*7^j)
    (dv : (2:ℤ)*7^j ∣ v^2*t) : (7:ℤ)^l ∣ v^2 := by
  let g := Nat.gcd (7^j) (v^2).natAbs
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have u : 7^j ∣ (v^2).natAbs*t.natAbs := by
    have a : (7:ℤ)^j ∣ v^2*t := (dvd_mul_left ..).trans dv
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow] at a
    exact a
  have gu : g ∣ 7^j := Nat.gcd_dvd_left ..
  have gv : g ∣ (v^2).natAbs := Nat.gcd_dvd_right ..
  have b : 7^j / g ∣ t.natAbs := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [←mul_assoc,Nat.mul_div_cancel' gv,Nat.mul_div_cancel' gu];exact u
  have hn : 0<t.natAbs := by rw [Int.abs_eq_natAbs] at ht;omega
  have co : 7^l*t.natAbs≤2*7^j := by rw [Int.abs_eq_natAbs] at cap;exact_mod_cast cap
  have a : 7^l≤2*g := by
    apply le_of_mul_le_mul_right _ hn
    have b' := Nat.mul_le_mul_left g (Nat.le_of_dvd hn b)
    rw [Nat.mul_div_cancel' gu] at b'
    nlinarith
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp gu
  have le : l≤r := by
    by_contra! h
    have z := Nat.pow_le_pow_right (by decide : 0<7) (show r+1≤l by omega)
    rw [pow_succ] at z
    omega
  have m : 7^l ∣ (v^2).natAbs := (pow_dvd_pow 7 le).trans (hr ▸ gv)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact m

theorem safe (eq : x^2+d*A*x=3*d^2+t) (hd : d=2*7^j)
    (hp : A ≡ -197 [ZMOD (7:ℤ)^l]) (ht : 1≤ |t|) (cap : 7^l* |t|≤d)
    (i : ℕ) (guard : ¬ (7:ℤ)^l ∣ term (-197) 0 1 i ^2) :
    1≤ |term A d x i| := by
  by_contra! h
  have z : term A d x i=0 := abs_eq_zero.mp (by have := abs_nonneg (term A d x i);omega)
  have q := (congr A d x i).pow 2
  rw [z,zero_pow (by decide),mul_pow,Int.modEq_iff_dvd,sub_zero] at q
  have dv : d ∣ term A 0 1 i^2*t := by
    rw [show t=x^2+d*(A*x-3*d) by linear_combination -eq,mul_add]
    exact dvd_add q (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  rw [hd] at cap dv
  have v := force ht cap dv
  exact guard (by
    have r := (move hp i).pow 2
    rw [Int.modEq_iff_dvd] at r
    simpa using dvd_add r v)
end LucasSparseGuard

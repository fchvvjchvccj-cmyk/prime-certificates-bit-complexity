import Mathlib

/-! 位数为 6t+1 的全一输入。按六次分圆因子估计每个素数幂，单独计三进重数。 -/
namespace BitRace.Tower.Six

variable {t x q k : ℕ}

def num (t : ℕ) := 2^(6*t+1)-1

theorem expand (t : ℕ) : num t-1 = 2*(4^(3*t)-1) := by
  have lo : 1≤4^(3*t) := Nat.one_le_pow _ _ (by decide)
  rw [num,pow_succ,show 6*t=2*(3*t) by omega,pow_mul,show (2:ℕ)^2=4 by decide]
  omega

theorem three (ht : 2≤t) (dv : 3^k ∣ num t-1) : 3^k ≤ 9*t := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm : 3*t≠0 := by omega
  have lt : 1<4^(3*t) := one_lt_pow₀ (by decide) hm
  rw [expand t] at dv
  have d := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3 ∣ 2)).pow_left k).dvd_of_dvd_mul_left dv
  have le := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr d 3
  have h := Nat.multiplicity_pow_sub_pow (by decide : Odd (3:ℕ)) (by decide : 1<(4:ℕ))
    (by decide) (by decide) hm
  rw [one_pow,show (4:ℕ)-1=3 by decide,Nat.multiplicity_self (by decide)] at h
  rw [Nat.factorization_pow_self Nat.prime_three,Nat.factorization_def _ Nat.prime_three,h,
    ← Nat.factorization_def _ Nat.prime_three] at le
  have up := Nat.pow_le_pow_right (by decide : 0<3) le
  rw [pow_add,pow_one] at up
  have := Nat.ordProj_le 3 hm
  omega

theorem growth (ht : 2≤t) : 9*t ≤ (2^t)^2+2^t+1 := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have : 4≤2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
    rw [pow_succ 2 t]
    nlinarith

theorem onlyOne {a b : ℕ} (hq : q.Prime) (dv : q^k ∣ a*b)
    (dis : q ∣ a → ¬q ∣ b) : q^k ∣ a ∨ q^k ∣ b := by
  by_cases h : q ∣ a
  · exact .inl (((hq.coprime_iff_not_dvd.mpr (dis h)).pow_left k).dvd_of_dvd_mul_right dv)
  exact .inr (((hq.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_left dv)

theorem cyclo (hx : 4≤x) (even : 2 ∣ x) (hq : q.Prime) (ne : q≠3)
    (dv : q^k ∣ 2*(x^6-1)) : q^k ≤ x^2+x+1 := by
  have sq : 1≤x^2 := by nlinarith
  have sub := Nat.sub_add_cancel (by nlinarith : x≤x^2)
  have sub' := Nat.sub_add_cancel sq
  have no : ¬q ∣ 3 := fun h => ne (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hq.ne_one)
  have h₂ : q ∣ 2 → ¬q ∣ x^6-1 := by
    intro h u
    have eq := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one
    have t : 2 ∣ x^6 := dvd_trans even (dvd_pow_self _ (by decide))
    have lo := Nat.one_le_pow 6 x (by omega)
    subst q;omega
  rcases onlyOne hq dv h₂ with d|d
  · exact (Nat.le_of_dvd (by decide) d).trans (by omega)
  have eq : x^6-1=(x^2-1)*(x^4+x^2+1) := by
    apply Nat.sub_eq_of_eq_add
    nlinarith only [congrArg (fun z => z*(x^4+x^2+1)) sub']
  rw [eq] at d
  have h₃ : q ∣ x^2-1 → ¬q ∣ x^4+x^2+1 := by
    intro h v
    rw [show x^4+x^2+1=(x^2-1)*(x^2+2)+3 by
      nlinarith only [congrArg (fun z => z*(x^2+2)) sub']] at v
    exact no ((Nat.dvd_add_right (dvd_mul_of_dvd_left h _)).mp v)
  rcases onlyOne hq d h₃ with g|g
  · exact (Nat.le_of_dvd (by nlinarith) g).trans (by omega)
  rw [show x^4+x^2+1=(x^2-x+1)*(x^2+x+1) by
    nlinarith only [congrArg (fun z => z*(x^2+x+1)) sub]] at g
  have sep : q ∣ x^2-x+1 → ¬q ∣ x^2+x+1 := by
    intro l r
    have diff := Nat.dvd_sub r l
    rw [show x^2+x+1-(x^2-x+1)=2*x by omega] at diff
    have f : q ∣ x := by
      rcases hq.dvd_mul.mp diff with a|a
      · exact dvd_trans a even
      exact a
    have sqd : q ∣ x^2 := dvd_trans f (dvd_pow_self _ (by decide))
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_add sqd f)).mp r)
  rcases onlyOne hq g sep with v|v
  · exact (Nat.le_of_dvd (by omega) v).trans (by omega)
  exact Nat.le_of_dvd (by omega) v

theorem cap (ht : 2≤t) (hq : q.Prime) (dv : q^k ∣ num t-1) :
    q^k ≤ (2^t)^2+2^t+1 := by
  by_cases ne : q=3
  · subst q;exact (three ht dv).trans (growth ht)
  rw [expand t,show (4:ℕ)^(3*t)=(2^t)^6 by
    rw [← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul,show 2*(3*t)=t*6 by omega]] at dv
  exact cyclo (Nat.pow_le_pow_right (by decide : 0<2) ht) (dvd_pow_self _ (by omega)) hq ne dv

end BitRace.Tower.Six

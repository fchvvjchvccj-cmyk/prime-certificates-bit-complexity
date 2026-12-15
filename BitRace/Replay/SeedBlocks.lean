import BitRace.OffsetRace

/-! Every short interval is rich in numbers whose prime factors are at
most its length. An elementary binomial estimate with integer constants. -/
namespace BitRace.ShortSeeds
open Finset

variable {T J s b t : ℕ}

def Smooth (T x : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → p ≤ T

theorem binomial (ht : t ≤ T*J) (hT : 0 < T) :
    (t+T).choose T ≤ (3*(J+1))^T := by
  have term := single_le_sum (f := fun i => ((t+T).choose i : ℝ))
    (fun i _ => Nat.cast_nonneg _) (mem_range.mpr (Nat.lt_succ_self T))
  have fact := term.trans (Real.sum_choose_le_exp_pow (Nat.le_add_left T t))
  have le : Real.exp 1 / (T:ℝ) * (t+T) ≤ 3*((J:ℝ)+1) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (T:ℝ))]
    have h : (t:ℝ) ≤ T*(J:ℝ) := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
      (by positivity : 0 ≤ (t:ℝ)+T)]
  rw [Nat.cast_add] at fact
  have bound := (fact.trans (pow_le_pow_left₀ (by positivity) le T))
  exact_mod_cast bound

theorem smooth_count (hT : 2 ≤ T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (ht : t ≤ T*J)
    {D : Finset ℕ} (sub : D ⊆ range T)
    (bad : ∀ i ∈ D, ¬ Smooth T (t+1+i)) : 2*s*D.card ≤ (s-1)*T := by
  classical
  have get (i : ℕ) (h : i ∈ D) : ∃ p, Nat.Prime p ∧ p ∣ t+1+i ∧ T < p := by
    have no := bad i h
    unfold Smooth at no
    push Not at no
    exact no
  choose! prime hp using get
  let N := (t+T).choose T
  have pos : 0 < N := Nat.choose_pos (Nat.le_add_left T t)
  have support (i) (h : i ∈ D) : prime i ∈ N.primeFactors := by
    obtain ⟨pr,dv,big⟩ := hp i h
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr,?_,pos.ne'⟩
    unfold N
    rw [show t+T = (t+1)+T-1 by omega,pr.dvd_choose_add_sub_one_iff big]
    exact ⟨i,mem_range.mp (sub h),dv⟩
  have inj : Set.InjOn prime D := by
    intro i hi j hj eq
    have a := (hp i hi).2.1
    have b := (hp j hj).2.1
    rw [← eq] at b
    have big := (hp i hi).2.2
    have ii := mem_range.mp (sub hi)
    have jj := mem_range.mp (sub hj)
    have h : t+1+i ≡ t+1+j [MOD prime i] :=
      (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
    exact (Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt (by omega) (by omega)
  have prod : T^D.card ≤ N := by
    have divis : (∏ i ∈ D, prime i) ∣ N := by
      have sub' : D.image prime ⊆ N.primeFactors := image_subset_iff.mpr support
      have d := (prod_dvd_prod_of_subset _ _ (fun i => i) sub').trans (Nat.prod_primeFactors_dvd N)
      rwa [prod_image inj] at d
    refine le_trans ?_ (Nat.le_of_dvd pos divis)
    rw [← prod_const]
    exact prod_le_prod fun i hi => (hp i hi).2.2.le
  apply (Nat.pow_le_pow_iff_right (show 1 < T by omega)).mp
  calc
    T^(2*s*D.card) = (T^D.card)^(2*s) := by rw [mul_comm (2*s),pow_mul]
    _ ≤ ((3*(J+1))^T)^(2*s) := Nat.pow_le_pow_left (prod.trans (binomial ht (by omega))) _
    _ = ((3*(J+1))^(2*s))^T := by rw [← pow_mul,mul_comm T,pow_mul]
    _ ≤ (T^(s-1))^T := Nat.pow_le_pow_left span _
    _ = _ := (pow_mul _ _ _).symm

theorem generated {P : ℕ → Prop} (small : ∀ d, 0 < d → d ≤ T → P d)
    (mul : ∀ a b, P a → P b → P (a*b)) (hT : 1 ≤ T)
    (pos : 0 < t) (smooth : Smooth T t) : P t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases one : t = 1
    · exact small t pos (by omega)
    obtain ⟨p,pr,q,eq⟩ := Nat.exists_prime_and_dvd one
    have h : 0 < q := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at eq;omega
    have lt : q < t := by have := Nat.mul_lt_mul_of_pos_right pr.one_lt h;omega
    have sq : Smooth T q := fun r hr dv => smooth r hr (dv.trans ⟨p,eq.trans (mul_comm _ _)⟩)
    exact eq.symm ▸ mul p q (small p pr.pos (smooth p pr ⟨q,eq⟩)) (ih q lt h sq)

end BitRace.ShortSeeds

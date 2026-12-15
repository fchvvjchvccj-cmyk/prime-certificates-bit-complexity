import BitRace.Replay.SeedSignal

namespace BitRace.ShortSeeds
open Finset

variable {M T s J D L : ℕ} [NeZero M] {g : ZMod M}

theorem rows_lower (fits : L ≤ M) (pos : 0 < D) (eq : g^D = 1)
    (u : (ZMod M)ˣ) (c : ZMod M)
    (row : ∀ t < L, (T:ℚ)^2 * color g u c ^ 2 ≤ (s:ℚ)^2 * run T (color g u) c (c*t) ^ 2) :
    L * ((T:ℚ)^2 * color g u c ^ 2) ≤
      (s:ℚ)^2 * ∑ z, run T (color g u) c z ^ 2 := by
  by_cases zero : color g u c = 0
  · rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have live := supported pos eq u c zero
  let v (t : ℕ) := c*t
  have inj : Set.InjOn v (range L) := by
    intro i hi j hj same
    have a := (mem_range.mp hi).trans_le fits
    have b := (mem_range.mp hj).trans_le fits
    have cast : (i:ZMod M) = (j:ZMod M) := live.mul_left_cancel same
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp cast).eq_of_lt_of_lt a b
  calc
    _ = ∑ _t ∈ range L, (T:ℚ)^2 * color g u c ^ 2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ t ∈ range L, (s:ℚ)^2 * run T (color g u) c (v t) ^ 2 :=
      sum_le_sum fun t h => row t (mem_range.mp h)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have le := sum_le_sum_of_subset_of_nonneg (s := (range L).image v)
        (t := univ) (f := fun z => run T (color g u) c z ^ 2) (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      rwa [sum_image inj] at le

theorem block_lower (hs : 1 ≤ s) (hT : 2 ≤ T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (max : L ≤ T*J) (fits : L ≤ M)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T)
    (u : (ZMod M)ˣ) (c : ZMod M) :
    L * ((T:ℚ)^2 * color g u c ^ 2) ≤
      (s:ℚ)^2 * ∑ z, run T (color g u) c z ^ 2 := by
  exact rows_lower fits pos eq u c
    (fun _ h => signal hs hT span ((le_of_lt h).trans max) pos eq seed u c)

theorem fill (hs : 1 ≤ s) (hT : 2 ≤ T) (enough : s^2 < T)
    (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (cover : s^2*M < T^2*J)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T) :
    ∀ u : (ZMod M)ˣ, member g u := by
  have unit : Seeds M T := by
    intro i hi le
    exact (ZMod.isUnit_iff_coprime _ _).mp (invertible pos eq (seed i hi le))
  intro u
  by_contra bad
  let L := min M (T*J)
  have R : s^2*M < L*T := by
    unfold L
    rcases le_total M (T*J) with le|le
    · rw [min_eq_left le,mul_comm M T]
      exact Nat.mul_lt_mul_of_pos_right enough (NeZero.pos M)
    · rw [min_eq_right le,show T*J*T = T^2*J by ring]
      exact cover
  let f := color g u
  have mf : 0 < mass f := by
    have one : f 1 = 1 := color_one bad
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_univ _,by rw [one];norm_num⟩
  have le := sum_le_sum (s := univ) (fun c _ =>
    block_lower hs hT span (min_le_right M (T*J)) (min_le_left M (T*J)) pos eq seed u c)
  rw [← mul_sum,← mul_sum,← mul_sum,total unit (mean g u)] at le
  change (L:ℚ)*((T:ℚ)^2*mass f) ≤ (s:ℚ)^2 * (T * (M*mass f)) at le
  have rat : (s:ℚ)^2*M < (L:ℚ)*T := by exact_mod_cast R
  have good : 0 < (T:ℚ)*mass f := by positivity
  nlinarith only [le,mul_lt_mul_of_pos_right rat good]

theorem consequence (pos : 0 < D) (eq : g^D = 1)
    (all : ∀ u : (ZMod M)ˣ, member g u) :
    IsCyclic (ZMod M)ˣ ∧ M.totient ∣ D := by
  obtain ⟨v,rfl⟩ := invertible pos eq (show member g g from ⟨1,pow_one _⟩)
  have cyc : IsCyclic (ZMod M)ˣ := by
    refine ⟨v,fun x => ?_⟩
    obtain ⟨k,h⟩ := all x
    exact ⟨k,by change v ^ (k:ℤ) = x; rw [zpow_natCast];exact Units.ext (by rw [Units.val_pow_eq_pow_val,h])⟩
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod M)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at hx
  refine ⟨cyc,?_⟩
  rw [← hx,orderOf_dvd_iff_pow_eq_one]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val,Units.val_one];exact power eq (all x))

end BitRace.ShortSeeds

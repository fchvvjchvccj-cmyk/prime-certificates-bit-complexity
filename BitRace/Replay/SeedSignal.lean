import BitRace.Replay.SeedBlocks
import BitRace.Replay.SeedColor
import BitRace.Replay.SeedMoment

/-! Missing seeds are treated adversarially, with a loss of two
per location. A full progression of known values is unnecessary. -/
namespace BitRace.ShortSeeds
open Finset

variable {M T s J D t : ℕ} [NeZero M] {g : ZMod M}

def Generated (g : ZMod M) (T : ℕ) := ∀ i : ℕ, 0 < i → i ≤ T → member g i

omit [NeZero M] in
theorem smooth_member (hT : 1 ≤ T) (seed : Generated g T) (pos : 0 < t) (h : Smooth T t) :
    member g t := by
  apply generated (P := fun i => member g i) seed _ hT pos h
  rintro a b ⟨u,hu⟩ ⟨v,hv⟩
  exact ⟨u+v,by rw [pow_add,hu,hv,Nat.cast_mul]⟩

omit [NeZero M] in
theorem signed (hs : 1 ≤ s) (hT : 2 ≤ T) (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (ht : t ≤ T*J)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T)
    (u : (ZMod M)ˣ) (c : ZMod M) (hz : color g u c ≠ 0) :
    (T:ℚ) ≤ (s:ℚ)*(color g u c * run T (color g u) c (c*t)) := by
  classical
  let C := color g u c
  change C ≠ 0 at hz
  have one : C^2 = 1 := by
    rcases color_cases g u c with h|h|h <;> change C = _ at h <;> simp_all
  let A := (range T).filter fun i => ¬ Smooth T (t+1+i)
  have cnt : 2*s*A.card ≤ (s-1)*T := smooth_count hT span ht (filter_subset _ _)
    (fun _ m => (mem_filter.mp m).2)
  let f (i : ℕ) := color g u (c*t+c*(i+1))
  have bound (i : ℕ) (hi : i ∈ range T) : 1 - (if i ∈ A then (2:ℚ) else 0) ≤ C*f i := by
    split
    next _ =>
      have choices : f i = 0 ∨ f i = 1 ∨ f i = -1 := color_cases _ _ _
      have sides : C = 1 ∨ C = -1 := (color_cases g u c).resolve_left hz
      rcases sides with h|h <;> rcases choices with v|v|v <;> norm_num [h,v]
    next good =>
      have ok : Smooth T (t+1+i) := by simpa [A,hi] using good
      have h := smooth_member (by omega : 1 ≤ T) seed (by omega) ok
      have same : f i = C := by
        change color g u (c*t+c*(i+1)) = _
        rw [show (c*(t:ZMod M)+c*(i+1)) = c*((t+1+i:ℕ):ZMod M) by push_cast;ring]
        exact invariant pos eq h u c
      rw [same,← sq,one,sub_zero]
  have lo := sum_le_sum bound
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← sum_filter,
      sum_const,nsmul_eq_mul,← mul_sum] at lo
  have filter : (range T).filter (fun i => i ∈ A) = A :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [filter] at lo
  have cast : 2*(s:ℚ)*A.card+T ≤ (s:ℚ)*T := by
    rw [Nat.sub_mul,one_mul] at cnt
    have := Nat.le_mul_of_pos_left T hs
    exact_mod_cast (show 2*s*A.card+T ≤ s*T by omega)
  let v := run T (color g u) c (c*t)
  have large : (T:ℚ) ≤ (s:ℚ)*(C*v) := by
    change (T:ℚ)-A.card*2 ≤ C*v at lo
    nlinarith only [cast,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℚ) s)]
  exact large

omit [NeZero M] in
theorem signal (hs : 1 ≤ s) (hT : 2 ≤ T) (span : (3*(J+1))^(2*s) ≤ T^(s-1)) (ht : t ≤ T*J)
    (pos : 0 < D) (eq : g^D = 1) (seed : Generated g T)
    (u : (ZMod M)ˣ) (c : ZMod M) :
    (T:ℚ)^2 * color g u c ^ 2 ≤ (s:ℚ)^2 * run T (color g u) c (c*t) ^ 2 := by
  classical
  let C := color g u c
  by_cases hz : C = 0
  · rw [show color g u c = 0 from hz]
    norm_num
    positivity
  have one : C^2 = 1 := by
    rcases color_cases g u c with h|h|h <;> change C = _ at h <;> simp_all
  have large := signed hs hT span ht pos eq seed u c hz
  change (T:ℚ) ≤ (s:ℚ)*(C * run T (color g u) c (c*t)) at large
  have square := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℚ) _) large 2
  rw [mul_pow,mul_pow,one,one_mul] at square
  change _ * C^2 ≤ _
  rwa [one,mul_one]

end BitRace.ShortSeeds

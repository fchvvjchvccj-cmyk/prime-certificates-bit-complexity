import BitRace.OctantRace

/-! A small set of natural indices for arbitrary requested projections.
Each split above two has distinct summands. -/
namespace BitRace.Relations
open Finset

def left (t : ℕ) := (t-1)/2
def right (t : ℕ) := t-left t

theorem parts {t : ℕ} (h : 3 ≤ t) :
    0 < left t ∧ left t < right t ∧ right t < t ∧ left t + right t = t := by
  unfold right left
  omega

def band (c : ℕ) := Icc (c-2) (c+2)
def levels (b t : ℕ) := (range (b+1)).biUnion fun d => band (t/2^d)
def pool (b : ℕ) (D : Finset ℕ) := Icc 1 5 ∪ D.biUnion (levels b)

variable {t u b : ℕ} {D : Finset ℕ}

theorem cheap_band (c : ℕ) : (band c).card ≤ 5 := by
  rw [band,Nat.card_Icc]
  omega

theorem cheap_levels (b t : ℕ) : (levels b t).card ≤ (b+1)*5 := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,card_range,smul_eq_mul] using
    (sum_le_sum (s := range (b+1)) (fun d _ => cheap_band (t/2^d)))

theorem pool_bound (b : ℕ) (D : Finset ℕ) :
    (pool b D).card ≤ 5 + D.card*((b+1)*5) := by
  refine (card_union_le _ _).trans (Nat.add_le_add (by decide +kernel) ?_)
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s := D) (fun t _ => cheap_levels b t))

theorem small_mem (b : ℕ) (D : Finset ℕ) (h : 1 ≤ t) (ht : t ≤ 5) : t ∈ pool b D :=
  mem_union_left _ (mem_Icc.mpr ⟨h,ht⟩)

theorem target_mem (b : ℕ) (ht : t ∈ D) : t ∈ pool b D := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨0,by simp,?_⟩⟩)
  rw [band,mem_Icc,pow_zero,Nat.div_one]
  omega

theorem closed (size : ∀ t ∈ D, t < 2^b) (mem : u ∈ pool b D) (hu : 3 ≤ u) :
    left u ∈ pool b D ∧ right u ∈ pool b D := by
  obtain ⟨h₁,h₂,h₃,_⟩ := parts hu
  by_cases small : u ≤ 5
  · exact ⟨small_mem _ _ h₁ (by omega),small_mem _ _ (by omega) (by omega)⟩
  obtain ⟨t,ht,inside⟩ := mem_biUnion.mp ((mem_union.mp mem).resolve_left
    (fun h => small (mem_Icc.mp h).2))
  obtain ⟨d,hd,hit⟩ := mem_biUnion.mp inside
  rw [band,mem_Icc] at hit
  have le : d ≤ b := Nat.le_of_lt_succ (mem_range.mp hd)
  have lt : d < b := by
    by_contra! bad
    have eq : d = b := by omega
    rw [eq,Nat.div_eq_of_lt (size _ ht)] at hit
    omega
  have near : left u ∈ band (t/2^(d+1)) ∧ right u ∈ band (t/2^(d+1)) := by
    simp only [band,mem_Icc,pow_succ,← Nat.div_div_eq_div_mul,right,left]
    omega
  have step {x : ℕ} (h : x ∈ band (t/2^(d+1))) : x ∈ pool b D :=
    mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr
      ⟨d+1,mem_range.mpr (by omega),h⟩⟩)
  exact ⟨step near.1,step near.2⟩

end BitRace.Relations

import tools.e3.IntervalRatio

/-! 固定原区间，记录通过条件且能被 d 整除的项。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}

def keep (y L : ℕ) (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  ((range (y+L)) \ range y).filter fun i => d ∣ i+1 ∧ ∀ q ∈ S, ¬ q ∣ i+1

def total (y L : ℕ) (S : Finset ℕ) (d : ℕ) : ℝ := d * ((keep y L S d).card : ℝ)

theorem total_nonneg : 0 ≤ total y L S d := by unfold total;positivity

theorem total_le (sub : S ⊆ T) : total y L T d ≤ total y L S d := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,dv,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,dv,fun q hq => h q (sub hq)⟩

theorem start (hd : 0 < d) : |total y L ∅ d - (L:ℝ)| ≤ d := by
  let f := fun i : ℕ => d ∣ i+1
  have eq : keep y L ∅ d = ((range (y+L)).filter f) \ ((range y).filter f) := by
    ext i
    simp [keep,f]
    by_cases dvd : d ∣ i+1 <;> simp [dvd]
  have sub : (range y).filter f ⊆ (range (y+L)).filter f :=
    filter_subset_filter _ (range_mono (Nat.le_add_right _ _))
  rw [total,eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    Nat.card_multiples,Nat.card_multiples]
  have z (n : ℕ) : (d:ℝ) * ↑(n/d) + ↑(n%d) = n := by exact_mod_cast Nat.div_add_mod n d
  have hi (n : ℕ) : (↑(n%d):ℝ) < d := by exact_mod_cast Nat.mod_lt n hd
  have lo (n : ℕ) : (0:ℝ) ≤ ↑(n%d) := by positivity
  have he := z (y+L)
  rw [Nat.cast_add] at he
  rw [abs_sub_le_iff]
  constructor <;> linarith [z y,hi y,hi (y+L),lo y,lo (y+L)]

theorem split (hd : q.Coprime d) :
    total y L (insert q S) d = total y L S d - total y L S (q*d)/(q:ℝ) := by
  by_cases h : q = 0
  · subst q
    simp at hd
    subst d
    simp [total,keep]
  let f := fun i : ℕ => q ∣ i+1
  have hit : (keep y L S d).filter f = keep y L S (q*d) := by
    ext i
    simp only [keep,mem_filter,f]
    constructor
    · rintro ⟨⟨a,b,c⟩,e⟩
      exact ⟨a,hd.mul_dvd_of_dvd_of_dvd e b,c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,(dvd_mul_left _ _).trans b,c⟩,(dvd_mul_right _ _).trans b⟩
  have miss : (keep y L S d).filter (fun i => ¬f i) = keep y L (insert q S) d := by
    ext i
    simp only [keep,mem_filter,f,forall_mem_insert]
    tauto
  have cnt := card_filter_add_card_filter_not (s:=keep y L S d) f
  rw [hit,miss] at cnt
  have real := congrArg Nat.cast (α:=ℕ) (β:=ℝ) cnt
  rw [Nat.cast_add] at real
  unfold total
  rw [Nat.cast_mul,← real]
  field_simp
  ring

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

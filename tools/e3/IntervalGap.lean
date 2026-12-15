import tools.e3.IntervalLower

/-! 大于截断点的素数单独扣除。模数的大小无需上限。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
variable {k u : ℕ}

theorem multiple (lo : Q ≤ q) (hq : 0 < q) (len : Q ≤ L) :
    Q*(keep y L ∅ q).card ≤ 2*L := by
  have a := (abs_sub_le_iff.mp (start (y:=y) (L:=L) hq)).1
  rw [total] at a
  have b : q*(keep y L ∅ q).card ≤ L+q := by
    exact_mod_cast (show (q:ℝ)*((keep y L ∅ q).card:ℝ) ≤ (L:ℝ)+q by linarith)
  by_cases eq : (keep y L ∅ q).card = 0
  · simp [eq]
  have := Nat.mul_le_mul_right ((keep y L ∅ q).card-1) lo
  rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at this
  omega

theorem survivors (hl : 1 ≤ l) (room : 2^(budget l+l) ≤ L)
    (hu : 0 < u) (count : u.primeFactors.card ≤ k)
    (safe : 2^(11*(l-1).size+1)*(2*k) < 2^l) (y : ℕ) :
    ∃ i, y ≤ i ∧ i < y+L ∧ (i+1).Coprime u := by
  let S := u.primeFactors.filter (fun q => q < 2^l)
  let T := u.primeFactors \ S
  let E := T.biUnion (keep y L ∅)
  have len : 2^l ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left l (budget l))).trans room
  have hs : ∀ q ∈ S, Nat.Prime q ∧ q < 2^l := fun q m =>
    ⟨(Nat.mem_primeFactors.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  have lo : L ≤ 2^(11*(l-1).size+1)*(keep y L S 1).card := by
    exact_mod_cast lower (y:=y) hl hs room
  have hi : 2^l*E.card ≤ 2*k*L := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    calc
      _ ≤ ∑ _q ∈ T, 2*L := by
        apply sum_le_sum
        intro q m
        obtain ⟨a,b⟩ := mem_sdiff.mp m
        have hq := (Nat.mem_primeFactors.mp a).1
        exact multiple (le_of_not_gt (fun lt => b (mem_filter.mpr ⟨a,lt⟩))) hq.pos len
      _ = 2*T.card*L := by rw [sum_const,smul_eq_mul];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        ((card_le_card (sdiff_subset (s:=u.primeFactors) (t:=S))).trans count))
  have strict : E.card < (keep y L S 1).card := by
    by_contra! le
    have h0 : 0 < L := lt_of_lt_of_le (by positivity) len
    apply (Nat.mul_lt_mul_of_pos_right safe h0).not_ge
    calc
      _ ≤ 2^l*(2^(11*(l-1).size+1)*E.card) :=
        Nat.mul_le_mul_left _ (lo.trans (Nat.mul_le_mul_left _ le))
      _ = 2^(11*(l-1).size+1)*(2^l*E.card) := by ring
      _ ≤ _ := by rw [mul_assoc (2^_) (2*k)];exact Nat.mul_le_mul_left _ hi
  obtain ⟨i,yes,no⟩ := exists_mem_notMem_of_card_lt_card strict
  obtain ⟨m,_,good⟩ := mem_filter.mp yes
  obtain ⟨up,low⟩ := mem_sdiff.mp m
  refine ⟨i,le_of_not_gt (fun h => low (mem_range.mpr h)),mem_range.mp up,?_⟩
  apply Nat.coprime_of_dvd
  intro q hq qi qu
  have factor := Nat.mem_primeFactors.mpr ⟨hq,qu,hu.ne'⟩
  have tail : q ∈ T := mem_sdiff.mpr ⟨factor,fun s => good q s qi⟩
  exact no (mem_biUnion.mpr ⟨q,tail,mem_filter.mpr ⟨m,qi,by simp⟩⟩)

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

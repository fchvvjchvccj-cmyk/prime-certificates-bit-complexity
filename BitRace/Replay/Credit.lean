import BitRace.Replay.Bridge

/-! Local resource accounting for the replay compiler. A proof may bound a
subtree once instead of expanding the weighted sum over all of its leaves. -/

namespace BitRace.Replay.Tree

def peak : Tree → ℕ
  | .halt _ => 1
  | .tick t => t.peak + 1
  | .fork l r => max l.peak r.peak + 1

/-- Expected reward for success minus the cost of one attempt. Both outcomes
of a toss pay for the read and the copy, including on a failing branch. -/
def credit (reward : ℚ) : Tree → ℚ
  | .halt ok => (if ok then reward else 0) - 1
  | .tick t => credit reward t - 1
  | .fork l r => (credit reward l + credit reward r) / 2 - 2

theorem peak_spec (t : Tree) :
    (∀ z ∈ t.leaves, t.time z ≤ t.peak) ∧ ∃ z ∈ t.leaves, t.time z = t.peak := by
  induction t with
  | halt ok => exact ⟨fun _ _ => le_rfl, [], Finset.mem_singleton_self _, rfl⟩
  | tick t ih =>
    obtain ⟨z, hz, he⟩ := ih.2
    exact ⟨fun _ h => Nat.succ_le_succ (ih.1 _ h), z, hz, congrArg Nat.succ he⟩
  | fork l r ihl ihr =>
    constructor
    · intro z hz
      cases z with
      | nil => exact (nil_not_mem _ _ hz).elim
      | cons d z =>
        cases d
        · exact Nat.succ_le_succ ((ihl.1 _ (left_mem.mp hz)).trans (le_max_left _ _))
        · exact Nat.succ_le_succ ((ihr.1 _ (right_mem.mp hz)).trans (le_max_right _ _))
    · rcases le_total l.peak r.peak with le | le
      · obtain ⟨z, hz, he⟩ := ihr.2
        exact ⟨true :: z, right_mem.mpr hz, by rw [time, peak, he, max_eq_right le]⟩
      · obtain ⟨z, hz, he⟩ := ihl.2
        exact ⟨false :: z, left_mem.mpr hz, by rw [time, peak, he, max_eq_left le]⟩

private def prize (R : ℚ) (flag : Bool) := if flag then R else 0

private def gain (R : ℚ) (t : Tree) (z : Bits) :=
  weight z * (prize R (t.accept z) - t.cost z)

private theorem gain_child (R : ℚ) (l r : Tree) (d : Bool) :
    ((((if d then r else l).leaves).image (List.cons d)).sum (gain R (fork l r))) =
      (if d then r else l).leaves.sum (gain R (if d then r else l)) / 2 - 1 := by
  let t := if d then r else l
  rw [Finset.sum_image (by intro x _ y _ h; exact (List.cons.inj h).2)]
  change t.leaves.sum _ = t.leaves.sum _ / 2 - 1
  rw [← t.mass_one, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hw : weight (d :: z) = weight z / 2 := by
    rw [weight, List.length_cons, pow_succ, weight]
    ring
  cases d <;> simp only [gain, hw, accept, cost, time, List.length_cons,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] <;> ring

theorem credit_eq_gain (R : ℚ) (t : Tree) :
    credit R t = t.leaves.sum (gain R t) := by
  induction t with
  | halt ok => simp [credit, leaves, gain, prize, weight, cost, time, accept]
  | tick t ih =>
    rw [credit, ih, leaves, ← t.mass_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [gain, cost, time, accept, Nat.cast_add, Nat.cast_one]
    ring
  | fork l r ihl ihr =>
    have hd : Disjoint (l.leaves.image (List.cons false)) (r.leaves.image (List.cons true)) := by
      rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
      simp at hy
    rw [credit, ihl, ihr, leaves, Finset.sum_union hd]
    have left := gain_child R l r false
    have right := gain_child R l r true
    simp only [Bool.false_eq_true, ↓reduceIte] at left right
    rw [left, right]
    ring

theorem credit_exact (R : ℚ) (t : Tree) :
    credit R t = R * t.mass - t.leaves.sum (fun z => weight z * (t.cost z : ℚ)) := by
  rw [credit_eq_gain, mass, good, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  unfold gain prize
  split <;> ring

theorem pays_iff_credit (t : Tree) (b : ℕ) : t.Pays b ↔ 0 < credit (CM.U b) t := by
  rw [credit_exact, sub_pos]
  rfl

end BitRace.Replay.Tree

namespace BitRace.Replay

/-- A single exact interface: max for the verifier and expected surplus
for the generator. No mass, clock or retry factor is implicit in the jobs. -/
theorem local_iff (T : ℕ → Tree) (b : ℕ) :
    VerifyAll T b ∧ GenerateAll T b ↔
      ∀ n : ℕ, n.size = b → (T n).peak + 1 < CM.V b ∧
        (n.Prime → 0 < Tree.credit (CM.U b) (T n)) := by
  constructor
  · rintro ⟨he, hf⟩ n hs
    obtain ⟨z, hz, hz'⟩ := (T n).peak_spec.2
    exact ⟨hz' ▸ he n hs z hz, fun hp => ((T n).pays_iff_credit b).mp (hf n hp hs)⟩
  · intro h
    exact ⟨fun n hs z hz => lt_of_le_of_lt (Nat.succ_le_succ ((T n).peak_spec.1 z hz))
      (h n hs).1, fun p hp hs => ((T p).pays_iff_credit b).mpr ((h p hs).2 hp)⟩

theorem frozen_of_local {S : Type} [Fintype S] (P : Plan S) (valid : Valid P.tree)
    {b₀ : ℕ} (h : ∀ b ≥ b₀, ∀ n : ℕ, n.size = b →
      (P.tree n).peak + 1 < CM.V b ∧ (n.Prime → 0 < Tree.credit (CM.U b) (P.tree n))) :
    D3.Frozen :=
  frozen_of_replay P valid (E := b₀) (F := b₀)
    (fun b hb => ((local_iff P.tree b).mpr (h b hb)).1)
    (fun b hb => ((local_iff P.tree b).mpr (h b hb)).2)

end BitRace.Replay

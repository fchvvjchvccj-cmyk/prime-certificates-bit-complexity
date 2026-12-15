import BitRace.EF.Criterion.DivisorWord

/-! 随机字宽度 1+⌊3b/8⌋。沿用低位优先的连续字、原可执行判据和完整树收益，
    不请求额外因子或额外候选。显式起点仅为充分条件。 -/

namespace BitRace.EF.Criterion.LargeOrder.Slim

open BitRace.Replay OddCredit

variable {p b w m : ℕ} {T : Tree} {S : Type}

def width (b : ℕ) := 1 + 3*b/8
def overhead (b : ℕ) := 5 * 2^32 + (b+31)/32
def threshold (b : ℕ) := overhead b + radius b + b.size + 3

theorem size_control {j : ℕ} (hj : 16 ≤ j) : 256 * (j+1) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem fits (hb : 2^42 ≤ b) : threshold b ≤ width b ∧ width b + 2 ≤ b := by
  have hs : b.size ≤ b/256 := Nat.size_le.mpr
    (lt_of_lt_of_le (by omega) (size_control (j := b/256) (by omega)))
  unfold threshold overhead radius width
  omega

theorem count (hp : p.Prime) (hl : threshold p.size ≤ w) (hu : w + 2 ≤ p.size) :
    (misses p w).card * (8*p.size) ≤ 2^w := by
  have hw : 2 ^ w < p := (Nat.pow_lt_pow_right (by decide) (by omega : w < w+1)).trans_le
    (Nat.lt_size.mp (by omega))
  have hs := (miss_sum hp hw).trans (bound_shortOrders p (p-1))
  have ht : (p-1).divisors.card ≤ 2^overhead p.size := by
    apply DivisorBound.tau_bits (D := 32) (r := 5) _ _ (by decide)
    · have := hp.two_le
      omega
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_size_self _)
  calc
    _ ≤ 2^overhead p.size * 2^radius p.size * (8*2^p.size.size) := by
      exact Nat.mul_le_mul (hs.trans (Nat.mul_le_mul_right _ ht))
        (Nat.mul_le_mul_left _ (Nat.lt_size_self _).le)
    _ = 2^threshold p.size := by
      rw [threshold,pow_add,pow_add,pow_add,show 8 = (2:ℕ)^3 by decide]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hl

theorem failure_rate (hp : p.Prime) (hb : 2^42 ≤ p.size) :
    (rejected p (width p.size)).card * (8*p.size) ≤ 2^width p.size := by
  rw [rejected_eq]
  exact count hp (fits hb).1 (fits hb).2

theorem credit (hp : p.Prime) (hb : 2^42 ≤ p.size) (ht : Fast T p.size)
    (hr : Covers T p (width p.size)) : 1 < Tree.credit (CM.U p.size) T :=
  pays_of_count (by omega) (count hp (fits hb).1 (fits hb).2) (by have := (fits hb).2; omega)
    ht hr

theorem frozen [Fintype S] (P : OddPlan S) (hm : 2^42 ≤ m)
    (small : ∀ n : ℕ, n % 2 = 1 → n.size < m →
      (n.Prime → ∃ z, (P.tree n).accept z = true) ∧
      ∀ z, (P.tree n).accept z = true → n.Prime ∧ 0 < z.length ∧ z.length ≤ budget n.size)
    (spec : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ z,
      (P.tree n).accept z = true ↔
        ∃ i : Word (width n.size), z = tape (width n.size) i ∧ test n (i.val+1) = true)
    (reject : ∀ n : ℕ, n % 2 = 1 → m ≤ n.size → ∀ c : Bits, c.length ≤ budget n.size →
      (P.tree n).accept c = false → (P.tree n).time c + 2 < CM.V n.size) : D3.Frozen := by
  refine P.frozen (by omega : 65 ≤ m) ?_ (fun n ho hl => (small n ho hl).1) reject ?_
  · intro n ho z ha
    rcases lt_or_ge n.size m with hl | hl
    · obtain ⟨hp,hz,hh⟩ := (small n ho hl).2 z ha
      exact ⟨hp,hz,fun _ => hh⟩
    obtain ⟨i,rfl,h⟩ := (spec n ho hl z).mp ha
    refine ⟨sound (test_iff.mp h),?_,fun h' => (hl.not_gt h').elim⟩
    rw [length,width]
    omega
  · intro p ho hl hp
    apply credit hp (hm.trans hl) ((reject_iff (by omega)).mp (reject p ho hl))
    intro i hi
    exact (spec p ho hl _).mpr ⟨i,rfl,test_iff.mpr hi⟩

end BitRace.EF.Criterion.LargeOrder.Slim

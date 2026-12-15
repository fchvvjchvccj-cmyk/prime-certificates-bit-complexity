import BitRace.Replay.MarkedBase

/-! The three extra low bits are placed at the bottom of B before
the input scan. The user-supplied continuation sees an ordinary binary
integer on each stack. All three writes are part of the clock. -/
namespace BitRace.Marked
open WordScan Replay

variable {S : Type}

private def pre (M : S → Cmd S) (s : S) : S ⊕ Control → Cmd (S ⊕ Control)
  | .inl i => embed (M i)
  | .inr .last => .putB true (.inr .mark)
  | .inr .mark => .putB true (.inr (.read 0))
  | .inr _ => .putB false (.inl s)

private theorem lift_pre {M : S → Cmd S} (s : S) {p x a b t}
    (h : Runs M p x a b t) : Runs (pre M s) (.inl p) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [pre,h]; rfl)
  | read h _ ih => exact .read (by rw [pre,h]; rfl) ih
  | toss h _ _ l r => exact .toss (by rw [pre,h]; rfl) l r
  | putA h _ ih => exact .putA (by rw [pre,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [pre,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [pre,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [pre,h]; rfl) ih

structure Core (S : Type) where
  K : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  work : ℕ → Bits → ℕ
  run : ∀ (n : ℕ) (z : Bits), z.length = width n.size →
    Runs K q [] n.bits.reverse (base z).bits.reverse
      (TwoTests.ticks (work n z) (yes n z))

namespace Core
variable (B : Core S)

def tail (n : ℕ) (z : Bits) := TwoTests.ticks (B.work n z) (B.yes n z)
def tree (n : ℕ) := Tree.tick (.tick (.tick (loadTree 0 n.bits (B.tail n))))

def plan : Plan ((S ⊕ Control) ⊕ Control) where
  K := pre (controller B.K B.q) (.inr (.read 0))
  start := .inr .last
  tree := B.tree
  runs n := by
    have last : Runs (controller B.K B.q) (.inr (.read 0)) n.bits [] [false,true,true]
        (loadTree 0 n.bits (B.tail n)) := by
      apply load_run
      intro z hz
      rw [Nat.size_eq_bits_len] at hz
      rw [List.append_nil, ← bits]
      exact B.run n z (by simpa [digits,width] using hz)
    exact .putB rfl (.putB rfl (.putB rfl (lift_pre (.inr (.read 0)) last)))

theorem leaf (n : ℕ) (z : Bits) : z ∈ (B.tree n).leaves ↔ z.length = width n.size := by
  simp only [tree,Tree.leaves]
  rw [load_leaves 0 n.bits z _ (by intro; simp [tail]), Nat.size_eq_bits_len]
  simp [width, digits]

theorem spec (n : ℕ) (z : Bits) (hz : z.length = width n.size) :
    (B.tree n).time z = 2*n.size + 2*width n.size + B.work n z + 6 ∧
      (B.tree n).accept z = B.yes n z := by
  have h := load_time 0 n.bits z (B.tail n) (by simpa [digits,width,Nat.size_eq_bits_len] using hz)
  simp only [tail, Nat.size_eq_bits_len, TwoTests.ticks_accept, TwoTests.ticks_time,
    List.isEmpty_nil, Bool.and_true, hz] at h
  simp only [tree,Tree.time,Tree.accept]
  exact ⟨by omega, h.2⟩

theorem clocks (n : ℕ) (z : Bits) (hz : z.length = width n.size) :
    (B.tree n).time z + 1 = 2*n.size + 2*width n.size + B.work n z + 7 ∧
    (B.tree n).cost z = 2*n.size + 3*width n.size + B.work n z + 6 := by
  rw [Tree.cost, (B.spec n z hz).1]
  omega

def Deadline (n a : ℕ) := ∀ z : Bits, z.length = width n.size →
    2*n.size + 2*width n.size + B.work n z + 7 ≤ CM.V n.size + a

theorem deadline_iff (n a : ℕ) :
    B.Deadline n a ↔ ∀ w : Bits, w.length ≤ budget n.size → (B.tree n).accept w = false →
      (B.tree n).time w + 1 ≤ CM.V n.size + a := by
  constructor
  · intro h w _ _
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le (h z len))
  · intro h z hz
    obtain ⟨ht, ha⟩ := Tree.extend_leaf ((B.leaf n z).mpr hz) [false]
    have hv := h (z ++ [false]) (by
      rw [List.length_append,hz]; exact width_budget _) (by simp [ha])
    rwa [ht, (B.clocks n z hz).1] at hv

end Core
end BitRace.Marked

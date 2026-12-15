import BitRace.Replay.WordScan
import BitRace.OrderHandoff
import BitRace.Replay.OrderLimits

/-! A real first pass through the input. It leaves the reversed input on
stack A and the sampled base in most-significant-bit order on stack B.
The rest of the algorithm must account for accessing these two stacks. -/
namespace BitRace.WordScan
open Replay OrderSample EF.Criterion

theorem width_pos (b : ℕ) : 0 < width b := by unfold width; omega

theorem width_budget (b : ℕ) : width b + 1 ≤ budget b := by
  have : width b ≤ b + 1 := by unfold width; omega
  unfold budget
  nlinarith

theorem width_small {b : ℕ} (hb : 256 ≤ b) : width b ≤ b - 2 := by
  unfold width
  omega

private theorem log_room (b : ℕ) (hb : 1024 ≤ b) : 48*b.size + 96 ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b < 2048
    · have : b.size ≤ 11 := Nat.size_le.mpr h
      omega
    have half := ih (b/2) (by omega) (by omega)
    have step : (b/2).size = b.size - 1 := by
      rw [← Nat.div2_val, ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail, List.length_tail,
          Nat.size_eq_bits_len]
    omega

theorem fits {k p q u : ℕ} (hk : 2 ≤ k) (hi : k ≤ 6) (hb : 1024 ≤ p.size)
    (source : OddCredit.Source k p q u) : Fits p.size p u (width p.size) := by
  have small := (route_fits hk (by omega) source).1
  have h₁ := (Window.scale_bounds hk p.size).1
  have h₂ : p.size ≤ 3 * exponent k p.size := by
    unfold OrderSample.exponent
    nlinarith only [h₁, Nat.mul_le_mul_right (Window.scale k p.size) hi]
  have log := log_room _ hb
  have d : routeBits k p.size ≤ width p.size := by
    unfold routeBits wordLength width
    omega
  constructor
  · have room : 2 + width p.size * 2 ≤ p.size-1 := by unfold width; omega
    rw [mul_pow, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) room).trans
      (Nat.lt_size.mp (by omega))
  · exact small.2.trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) d) 2)

/-- A deterministic continuation. Its clock counts every step *before*
its own halt, including q acquisition, screening and stack movements. -/
structure Backend (S : Type) where
  K : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  work : ℕ → Bits → ℕ
  run : ∀ n : ℕ, ∀ z : Bits, z.length = width n.size →
    Runs K q [] n.bits.reverse (true :: z.reverse)
      (TwoTests.ticks (work n z) (yes n z))

namespace Backend
variable {S : Type} (B : Backend S)

def tail (n : ℕ) (z : Bits) := TwoTests.ticks (B.work n z) (B.yes n z)

def tree (n : ℕ) := loadTree 0 n.bits (B.tail n)

theorem tape (z : Bits) : (base z).bits.reverse = true :: z.reverse := by
  rw [base_bits, List.reverse_append]
  rfl

def plan : Plan (S ⊕ Control) where
  K := controller B.K B.q
  start := .inr (.read 0)
  tree := B.tree
  runs n := by
    refine load_run B.K B.q 0 n.bits [] [] (B.tail n) ?_
    intro z hz
    rw [Nat.size_eq_bits_len] at hz
    rw [List.append_nil, List.append_nil]
    exact B.run n z (by simpa [digits,width] using hz)

theorem leaf (n : ℕ) (z : Bits) : z ∈ (B.tree n).leaves ↔ z.length = width n.size := by
  rw [tree, load_leaves 0 n.bits z _ (by intro; simp [tail]), Nat.size_eq_bits_len]
  simp [width, digits]

theorem spec (n : ℕ) (z : Bits) (hz : z.length = width n.size) :
    (B.tree n).time z = 2*n.size + 2*width n.size + B.work n z + 3 ∧
      (B.tree n).accept z = B.yes n z := by
  have h := load_time 0 n.bits z (B.tail n) (by simpa [digits,width,Nat.size_eq_bits_len] using hz)
  simp only [tail, Nat.size_eq_bits_len, TwoTests.ticks_accept, TwoTests.ticks_time,
    List.isEmpty_nil, Bool.and_true, hz] at h
  unfold tree
  exact ⟨by omega, h.2⟩

theorem clocks (n : ℕ) (z : Bits) (hz : z.length = width n.size) :
    (B.tree n).time z + 1 = 2*n.size + 2*width n.size + B.work n z + 4 ∧
    (B.tree n).cost z = 2*n.size + 3*width n.size + B.work n z + 3 := by
  rw [Tree.cost, (B.spec n z hz).1]
  omega

/-- Rejecting extensions of complete leaves have *identical* verifier
clocks and are within the static budget. -/
theorem probe (n : ℕ) (z : Bits) (hz : z.length = width n.size) :
    (B.tree n).accept (z ++ [false]) = false ∧
    (B.tree n).time (z ++ [false]) + 1 = 2*n.size + 2*width n.size + B.work n z + 4 ∧
    (z ++ [false]).length ≤ budget n.size := by
  obtain ⟨ht, ha⟩ := Tree.extend_leaf ((B.leaf n z).mpr hz) [false]
  rw [ht, ha]
  exact ⟨by simp, (B.clocks n z hz).1, by
    rw [List.length_append, hz]; exact width_budget _⟩

def Served (p : ℕ) : Prop :=
  ∃ k q u, 2 ≤ k ∧ k ≤ 6 ∧ OddCredit.Source k p q u ∧
    ∀ z : Bits, z.length = width p.size →
      Evidence p q 0 u (base z ^ u % p) k (Window.scale k p.size) → B.yes p z = true

/-- The same estimate as the width-optimized sampler, with a single
k-independent finite-state loader. -/
theorem served_rare {p : ℕ} (hp : p.Prime) (hb : 1024 ≤ p.size) (use : B.Served p) :
    2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1 := by
  obtain ⟨k,q,u,hk,hi,source,route⟩ := use
  have matchSize := fits hk hi hb source
  obtain ⟨hq, rep, big⟩ := source
  refine (short_spec hp (by omega) (t := B.tree p) (q := q) (u := u) (d := width p.size)
    ⟨hq, rep, matchSize, fun z hz => (B.leaf p z).mp hz, ?_⟩).2
  intro z mem order
  have len := (B.leaf p z).mp mem
  have lo := base_small (p := p) (by omega) (z := z) (len.trans_le matchSize.short)
  have ex : ExactOrder p q (base z ^ u % p) := by
    apply (projection_iff hp hq rep lo.1 lo.2).mpr
    intro bad
    rw [power_one_iff.mpr bad, orderOf_one] at order
    exact hq.ne_one order.symm
  rw [(B.spec p z len).2]
  refine route z len ⟨hq, by simpa using rep, power_of_exact hq hp.one_lt ?_, ?_⟩
  · rw [pow_one]; exact ex
  · simpa only [Nat.zero_add, pow_one] using screen_complete hk
      (small_k hk hi (by omega : 256 ≤ p.size)) (Window.scale_fits hk p) big rep hp

/-- F at one prime. No unconditional assumption that every p-1 contains
a suitable q is imposed. The prefix already loaded the integer and base. -/
theorem pay {p a : ℕ} (hp : p.Prime) (hb : 1024 + 2*a ≤ p.size)
    (clock : ∀ z : Bits, z.length = width p.size →
      2*p.size + 2*width p.size + B.work p z + 4 ≤ CM.V p.size + a)
    (route : B.Served p ∨ 2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1) :
    (B.tree p).Pays p.size := by
  have len := fun z hz => (B.leaf p z).mp hz
  apply pays_of_rare (a := a) (by omega) (fun z hz =>
    (len z hz).trans_le (width_small (by omega)))
  · intro z hz
    rw [(B.clocks p z (len z hz)).1]
    exact clock z (len z hz)
  · exact route.elim (B.served_rare hp (by omega)) id

end Backend
end BitRace.WordScan

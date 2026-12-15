import BitRace.Replay.FrameBill

/-! From the two ordinary stacks left by the marked scanner to the
branch following the low-order guard. The remaining primality algorithm
is explicitly supplied. -/
namespace BitRace.Frame
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Marked.MontGuard

variable {K n x : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} {go : Bool → S} {next : S → Cmd (Marked.MontGuard.Board K ⊕ S)}
    {tree : Tree} {u : Bits}

/-- The predicate specifies the branch taken by the circuit. Evaluating
the inverse in this definition is not a machine step or a hidden input. -/
def reject (K n x : ℕ) : Bool :=
  decide ((decode n ((2^K)^limbs n.size K) x)^12*x ≡ x [MOD n])

theorem through (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (ho : Odd n) (hx : x < n)
    (r : Runs (Marked.MontGuard.table e d go next) (.inr (go (reject K n x))) u
      (stack (ready e d (limbs n.size K) n x) []) [] tree) :
    Runs (Frame.table e d (Marked.MontGuard.table e d go next) (beginAt K 0))
      (reader .sep) u n.bits.reverse x.bits.reverse
      (timed (Frame.cost K n x + total K (limbs n.size K)) tree) ∧
    64 * full K n x ≤ n.size^2 := by
  refine ⟨?_,all_bound hk hb (Nat.size_le_size hx.le)⟩
  rw [timed_add]
  apply Frame.load e d _ _ (by omega)
  exact (complete_pass (y := 0) hk hb ho hx r).1

theorem raw_base {z : Bits} (hb : 2048 ≤ n.size) (len : z.length = WordScan.width n.size) :
    0 < Marked.base z ∧ Marked.base z < n := by
  obtain ⟨lo,hi⟩ := Marked.interval z
  rw [len] at hi
  have := Marked.square_fits hb
  exact ⟨lt_of_lt_of_le (by positivity) lo,by nlinarith⟩

theorem rejects_exactly {p : ℕ} {z : Bits} (hp : p.Prime) (hb : 2048 ≤ p.size)
    (len : z.length = WordScan.width p.size) :
    reject K p (Marked.base z) = true ↔
      orderOf (decode p ((2^K)^limbs p.size K) (Marked.base z) : ZMod p) ∣ 12 :=
  exit_iff hp (raw_base hb len).1 (raw_base hb len).2

/-- A generic interface for remaining work, including small and even
inputs. It now receives the actual ready sheet with no free preparation. -/
structure Backend (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (S : Type) where
  L : S → Cmd S
  q : S
  yes : ℕ → Bits → Bool
  work : ℕ → Bits → ℕ
  run : ∀ (n : ℕ) (z : Bits), z.length = WordScan.width n.size →
    Runs L q [] (stack (ready e d (limbs n.size K) n (Marked.base z)) []) []
      (TwoTests.ticks (work n z) (yes n z))

theorem timed_ticks (c t : ℕ) (ok : Bool) :
    timed c (TwoTests.ticks t ok) = TwoTests.ticks (c+t) ok := by
  induction c with
  | zero => rw [zero_add]; rfl
  | succ c ih =>
    rw [timed_succ,ih,Nat.succ_add,TwoTests.ticks]

namespace Backend

variable (B : Backend e d S)

def core (hk : 0 < K) : Marked.Core (Frame.Board K ⊕ S) where
  K := Frame.table e d B.L B.q
  q := reader .sep
  yes := B.yes
  work n z := Frame.cost K n (Marked.base z) + B.work n z
  run n z hz := by
    have r := Frame.load e d B.L B.q hk (B.run n z hz)
    rwa [timed_ticks] at r

def Deadline (n c : ℕ) := ∀ z : Bits, z.length = WordScan.width n.size →
    2*n.size + 2*WordScan.width n.size + (Frame.cost K n (Marked.base z) + B.work n z) + 7
      ≤ CM.V n.size + c

theorem raw_F {auth : ℕ → Bool} {c m : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*c ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p c)
    (sp : ∀ p : ℕ, p.Prime → m ≤ p.size → ∃ R, (B.core (by omega)).Raw auth R p) :
    ∀ b ≥ m, GenerateAll (B.core (by omega)).tree b :=
  (B.core (by omega)).raw_F (by omega : 131072+2*c ≤ m) e2 sp

end Backend
end BitRace.Frame

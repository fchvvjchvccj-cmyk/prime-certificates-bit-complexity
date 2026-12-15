import BitRace.Replay.StretchRange

/-! Eliminate fit and distance hypotheses once, uniformly in both generated
streams. The only arithmetic premise left is the charged machine transition
on well-formed inputs, including its output projection. -/
namespace BitRace.PowerClass.Stretch.Nineteen
open Replay

variable {S T Q : Type} {K u m : ℕ}

def vote (n : ℕ) (f g : Vector) (j : Slot) := decide (∀ i, cyclic f g i%n = cyclic f g j%n)

def Executes (A : Adapter Slot K u m) (B : Batch K m u S T) (j : Slot) : Prop :=
  ∀ {J n : ℕ} (f g : Vector), 0 < K → Odd n →
    (∀ i, f i < (2^K)^(J+1)) →
    (∀ i, cyclic f g i < (2^K)^(J+(J+2))) →
    cyclic f g j + n ≤ (2^K)^(J+(J+2)) →
    n < (2^K)^(J+(J+2)) →
    (∀ i, cyclic f g i < cyclic f g j + (2^K)^(J+(J+2)-(J+1))*n) →
    (∀ i, cyclic f g j < cyclic f g i + (2^K)^(J+(J+2)-(J+1))*n) →
    B.Works A.out (J+(J+2)) n (output A.pro (J+(J+2)) f g n 1 (2^(J+1))) (vote n f g j)

theorem stream_time (J n : ℕ) (hk : 0 < K) (pos : 0 < n) (width : J=(n.size+K+1)/K) :
    0 < J ∧ n < (2^K)^J := by
  rw [width]
  have hi := (Trim.bits_fit hk pos).2
  exact ⟨(Nat.le_div_iff_mul_le hk).mpr (by omega : 1*K ≤ n.size+K+1),by omega⟩

variable {A : Adapter Slot K u m} {B : Batch K m u S T} {j : Slot}
  {J n x : ℕ} {w a b : Bits} {tree : Tree} {P : S → Cmd S}

theorem filter_trace (exec : Executes A B j) (F : Feeder Q Slot K) (initial : Q)
    (use : Q → Bool) (go : Q → Bool → S) (hk : 0 < K) (big : 152 < 2^K)
    (odd : Odd n) (width : J = (n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (f g : Vector)
    (generated : (build F initial J n x).2 = (f,g))
    (bounded : use (build F initial J n x).1 = true → ∀ i, f i ≤ n ∧ g i ≤ n)
    (r : Runs P (go (build F initial J n x).1
      (if use (build F initial J n x).1 then vote n f g j else false)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (controller A F B use go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (charge u m J (use (build F initial J n x).1)) tree) := by
  refine round A B use go F initial (vote n f g j) hk odd.pos width hx src ?_ r
  intro hit
  rw [generated]
  have fit := (stream_time J n hk odd.pos width).2
  have all := capacity big odd.pos fit f g (fun i => (bounded hit i).1)
    (fun i => (bounded hit i).2)
  exact exec f g hk odd (fun i => (all i j).1) (fun i => (all i j).2.1)
    (all j j).2.2.1 (all j j).2.2.2.1 (fun i => (all i j).2.2.2.2)
    (fun i => (all j i).2.2.2.2)

end BitRace.PowerClass.Stretch.Nineteen

import BitRace.Replay.StretchMemo
import BitRace.Replay.StretchRebuild
import BitRace.Replay.StretchTime

/-! The only required contract of the arithmetic stage is its bit-level trace:
the two access tails survive, the modulus is projected from the returned rows,
and one Boolean reaches the caller. An unusable factor stream never enters
this stage and restores directly from the unreduced modulus lane. -/
namespace BitRace.PowerClass.Stretch
open Replay

variable {S T I Q : Type} {K u m : ℕ}

def merge (L : S → Cmd S) (R : T → Cmd T) : S ⊕ T → Cmd (S ⊕ T)
  | .inl s => embed Sum.inl (L s)
  | .inr t => embed Sum.inr (R t)

abbrev Restore (K m u : ℕ) (S : Type) := Trim.Addr (Trim.State K) m u S
abbrev Exit (K m u : ℕ) (S : Type) := Bool × Restore K m u S

structure Batch (K m u : ℕ) (S T : Type) where
  table : (Bool → Exit K m u S) → (Exit K m u S → Cmd (Exit K m u S)) → T → Cmd T
  start : T

/-- Exact continuation interface. An implementation has to prove this on
the actual rows. Presence of a factorization only in the logic is not enough. -/
def Batch.Works (B : Batch K m u S T) (D : Trim.Format K m u)
    (N n : ℕ) (src : List (Column m)) (answer : Bool) : Prop :=
  ∀ (go : Bool → Exit K m u S) (P : Exit K m u S → Cmd (Exit K m u S))
    (w a b : Bits) (tree : Tree),
    (∀ out, Trim.Holds D N n out → Runs P (go answer) w (stack out a) b tree) →
    Runs (B.table go P) B.start w (stack src a) b (timed (batchCost m N) tree)

structure Adapter (I : Type) (K u m : ℕ) where
  pro : Codec I K u m
  raw : Trim.Format K m u
  out : Trim.Format K m u
  same : raw.write = out.write
  load : ∀ f g d a b, raw.read (pro.write f g d a b) = d

theorem Adapter.loaded (A : Adapter I K u m) (N : ℕ) (f g : Vec I) (n a b : ℕ) :
    Trim.Holds A.raw N n (output A.pro N f g n a b) := by
  induction N generalizing f g n a b with
  | zero => exact .nil n
  | succ N ih => exact .cons (A.load _ _ _ _ _) (ih _ _ _ _ _)

theorem Adapter.frames (A : Adapter I K u m) (J n x : ℕ) :
    Trim.frame A.raw J n x = Trim.frame A.out J n x := by
  induction J generalizing n x with
  | zero => rfl
  | succ J ih => rw [Trim.frame,Trim.frame,A.same,ih]

/-- The controller fetches the low input block once and keeps the finite
transducer state and sample apart from the acceptance bit. No key update
requires a fresh stack pass. -/
abbrev Bank (Q S T : Type) (K m u : ℕ) :=
  Memo Q K × (T ⊕ Restore K m u S)

abbrev Whole (Q S T : Type) (K m u : ℕ) :=
  Addr (Bool × Memo Q K) u m (Bank Q S T K m u)

theorem finite_whole [Fintype Q] [Fintype S] [Fintype T] :
    Nonempty (Fintype (Whole Q S T K m u)) := ⟨inferInstance⟩

def resumeAt (z : Memo Q K) (v : Bool) : Exit K m u S :=
  (v,.inl (.entry (0,saved z)))

def resumeWith (D : Trim.Format K m u) (go : Q → Bool → S) (P : S → Cmd S)
    (key : Memo Q K) : Exit K m u S → Cmd (Exit K m u S) :=
  keyed (fun v => Trim.program (Trim.back D) (fun _ => go key.2 v) P)

def store (A : Adapter I K u m) (B : Batch K m u S T) (go : Q → Bool → S)
    (P : S → Cmd S) (z : Memo Q K) :
    T ⊕ Restore K m u S → Cmd (T ⊕ Restore K m u S) :=
  merge (B.table (resumeAt z) (resumeWith A.out go P z))
    (Trim.program (Trim.back A.raw) (fun _ => go z.2 false) P)

def gate (B : Batch K m u S T) (use : Q → Bool) (z : Memo Q K) : Bank Q S T K m u :=
  (z,if use z.2 then .inl B.start else .inr (.inl (.entry (0,saved z))))

def controller (A : Adapter I K u m) (F : Feeder Q I K) (B : Batch K m u S T)
    (use : Q → Bool) (go : Q → Bool → S) (P : S → Cmd S) :
    Whole Q S T K m u → Cmd (Whole Q S T K m u) :=
  machine (feederMap A.pro (remember F)) (gate B use ∘ Prod.snd) (keyed (store A B go P))

def charge (u m J : ℕ) (active : Bool) :=
  price u m J + ((if active then batchCost m (J+(J+2)) else 0) +
    Trim.price m u (J+(J+2)) J)

theorem charge_le (u m J : ℕ) (active : Bool) : charge u m J active ≤ roundCost u m J := by
  unfold charge roundCost
  split <;> omega

end BitRace.PowerClass.Stretch

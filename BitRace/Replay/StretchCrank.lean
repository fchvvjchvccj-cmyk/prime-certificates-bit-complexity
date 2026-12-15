import BitRace.Replay.StretchReport

/-! The index of a batch is not an instruction parameter. Only its
phase modulo four is. The moving column marker terminates the loop. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Crank
open Wheel Replay
variable {K J n p : ℕ} {S : Type} {a : Duo} {e : Wire K}

inductive PC (K : ℕ) where
  | mix (t : Fin 4) (i : Info K) (l : Slide.PC (Carry K) (5*K+1))
  | scan (spin : Bool) (t : Fin 4) (l : Slide.PC (Glance K) (5*K+1))

noncomputable section
local instance (K : ℕ) : Fintype (Info K) := by unfold Info; infer_instance
local instance (K : ℕ) : Fintype (Carry K) := by unfold Carry; infer_instance
local instance (K : ℕ) : Fintype (Note K) := by unfold Note; infer_instance
local instance (K : ℕ) : Fintype (Glance K) := by unfold Glance; infer_instance
deriving instance Fintype for PC
end

def start (K : ℕ) (s : Bool) (t : Fin 4) : PC K := .scan s t (.start (glance0 K))
def atMix (t : Fin 4) (i : Info K) : PC K := .mix t i (.start (beginMill K))

def after (f : PC K → S) (go : Bool → S) (s : Bool) (t : Fin 4) (q : Glance K) :=
  if s && q.2.2.2 then go q.2.2.1 else f (atMix t (writeInfo q))

def code (e : Wire K) (f : PC K → S) (go : Bool → S) : PC K → Cmd S
  | .mix t i l => Slide.code (mill e i) (f ∘ PC.mix t i)
       (fun _ => f (start K (decide (t=3)) (t+1))) l
  | .scan s t l => Slide.code (observe e s) (f ∘ PC.scan s t) (after f go s t) l

def Linked (P : S → Cmd S) (e : Wire K) (f : PC K → S) (go : Bool → S) :=
  ∀ x, P (f x)=code e f go x

variable {P : S → Cmd S} {f : PC K → S} {go : Bool → S} {w x y : Bits} {tree : Tree}

theorem act (h : Linked P e f go) (t : Fin 4) (hk : 8≤K)
    (sz : padded (2^K) J a) (ho : odd a)
    (r : Runs P (f (start K (decide (t=3)) (t+1))) w
      (stack (bed e J (jump K J a) n p) x) y tree) :
    Runs P (f (atMix t (advice K J a))) w
      (stack (bed e J a n p) x) y (timed (Mont.cycle K J) tree) := by
  let i := advice K J a
  let q := beginMill K
  let step := mill e i
  let out := bed e J (jump K J a) n p
  let dest := fun _ : Carry K => f (start K (decide (t=3)) (t+1))
  have l : Slide.Linked P step (f ∘ PC.mix t i) dest := fun p => h (.mix t i p)
  have eq : Slide.flow step q (bed e J a n p) =
      ((Slide.flow step q (bed e J a n p)).1,out) :=
    Prod.ext rfl (milled e hk sz ho n p)
  have u := Slide.stage l _ _ eq (by simp [out,size_bed]) (tree:=tree) (a:=x) (b:=y) (x:=w) r
  rw [size_bed] at u
  exact u

end BitRace.PowerClass.Stretch.Sparse.Descend.Crank

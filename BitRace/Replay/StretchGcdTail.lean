import BitRace.Replay.StretchEgress

/-! A concrete replacement for the final restore sweep of a Montgomery
call. Only a nonzero residue and a non-unit content trigger a split. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Tail
open Wheel Replay
variable {S I : Type} {K J n x m : ℕ}
    {A : Adapter I K (5*K+1) m} {e : Wire K} {C : S → Cmd S}
    {go : Bool × Bool → S} {w a b : Bits} {tree : Tree}

inductive PC (K : ℕ) where
  | load (x : Block K) (p : Slide.PC InputFlag (5*K+1))
  | loop (x : Block K) (vanish : Bool) (p : Crank.PC K)
  | undo (flag : Bool × Bool) (p : Slide.PC (Block K × Bool) (5*K+1))

noncomputable section
deriving instance Fintype for PC
end

def resume (f : PC K → S) (x : Block K) (z unit : Bool) :=
  f (.undo (z,!z && !unit) (.start (x,false)))

def code (A : Adapter I K (5*K+1) m) (e : Wire K) (f : PC K → S) (go : Bool × Bool → S) :
    PC K → Cmd S
  | .load x p => Slide.code (ingress e) (f ∘ PC.load x)
      (fun q => f (.loop x q.2.2 (Crank.start K false 0))) p
  | .loop x z p => Crank.code e (f ∘ PC.loop x z) (resume f x z) p
  | .undo r p => Slide.code (Book.finish A e) (f ∘ PC.undo r) (fun _ => go r) p

def Linked (L : S → Cmd S) (A : Adapter I K (5*K+1) m)
    (e : Wire K) (f : PC K → S) (go : Bool × Bool → S) :=
  ∀ s, L (f s)=code A e f go s

variable {f : PC K → S}

theorem restore (h : Linked C A e f go) (saved : x<2^K)
    (r : Bool × Bool) (u : Duo) (p : ℕ)
    (out : Runs C (go r) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.undo r (.start (low K x,false)))) w
      (stack (bed e J u n p) a) b (timed (Mont.cycle K J) tree) := by
  let src := bed e J u n p
  let v := Slide.flow (Book.finish A e) (low K x,false) src
  have l : Slide.Linked C (Book.finish A e) (f ∘ PC.undo r) (fun _ => go r) :=
    fun p => h (.undo r p)
  have eq : v=(v.1,Trim.frame A.raw J n x) := Prod.ext rfl (egress A e saved u J n p false)
  have step := Slide.stage (q:=(low K x,false)) (next:=v.1) (x:=w) (a:=a) (b:=b)
    (tree:=tree) l src _ eq (by simp [src,size_bed,Trim.frame_length]) out
  rw [show src.length=J from size_bed _ _ _ _ _] at step
  exact step

end BitRace.PowerClass.Stretch.Sparse.Descend.Tail

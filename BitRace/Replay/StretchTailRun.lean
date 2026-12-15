import BitRace.Replay.StretchGcdTail

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Tail
open Wheel Replay
variable {S I : Type} {K J n x m : ℕ}
    {A : Adapter I K (5*K+1) m} {e : Wire K} {C : S → Cmd S}
    {go : Bool × Bool → S} {w a b : Bits} {tree : Tree} {f : PC K → S}

def price (K J : ℕ) := (8*J+3)*Mont.cycle K J

theorem run [NeZero n] (h : Linked C A e f go) (hk : 8≤K) (hj : 0<J) (ho : Odd n)
    (room : 3*n ≤ (2^K)^J) (saved : x<2^K) (u v z : ZMod n)
    (out : Runs C (go (decide (v.val=0),splitFlag v.val n)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (.load (low K x) (.start first))) w
      (Pulse.frame e J z (u,v) ++ a) b (timed (price K J) tree) := by
  let H := (original first v.val n)
  let hot := decide (v.val=0)
  let root := (f ∘ PC.loop (low K x) hot)
  let back := resume f (low K x) hot
  let last := timed (Mont.cycle K J) tree
  let t := timed ((8*J+1)*Mont.cycle K J) last
  have g : Crank.Linked C e root back := fun p => h (.loop (low K x) hot p)
  have done : Crank.Post C e back J n H w a b last := by
    intro c _
    rw [← splitFlag_eq] at out
    exact restore h saved _ c (2^J) out
  have hv : v.val<n := ZMod.val_lt v
  have run0 := Crank.run g hk hj (fits hv room) (canPivot _ ho) done
  let src := Pulse.row e J u v z
  let q := (Slide.flow (ingress e) first src).1
  obtain ⟨same,eq⟩ := ingress_rows e (show v.val<(2^K)^J by omega) u.val z.val 0 1 n first
  have tag : q.2.2=hot := eq.trans (Bool.true_and _)
  have l : Slide.Linked C (ingress e) (f ∘ PC.load (low K x))
      (fun i => f (.loop (low K x) i.2.2 (Crank.start K false 0))) :=
    fun i => h (.load (low K x) i)
  have pass : Runs C (f (.loop (low K x) q.2.2 (Crank.start K false 0))) w
      (stack (bed e J H n 1) a) b t := by rw [tag];exact run0
  have len0 : src.length=J := len e _ _ _ _ _ _ _
  have step := Slide.stage (q:=first) (next:=q) (x:=w) (a:=a) (b:=b)
    (tree:=t) l src (bed e J H n 1) (Prod.ext rfl same)
    ((size_bed e J H n 1).trans len0.symm) pass
  rw [len0] at step
  rw [Pulse.frame,Pulse.post,price,show (8*J+3)*Mont.cycle K J=
    Mont.cycle K J+((8*J+1)*Mont.cycle K J+Mont.cycle K J) by ring,timed_add,timed_add]
  exact step

end BitRace.PowerClass.Stretch.Sparse.Descend.Tail

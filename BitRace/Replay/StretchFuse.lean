import BitRace.Replay.StretchAdaptive

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Fast
open Wheel Replay
variable {K J n x m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {e : Wire K} {C : S → Cmd S} {go : Bool → S} {w a b : Bits} {tree : Tree}
    {f : PC K → S}

theorem slow [NeZero n] (h : Linked C A e f go) (hk : 8≤K)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (out : Runs C (go (fails K J n)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (consult K (n:ZMod 11))) w (stack (Trim.frame A.raw J n x) a) b
      (timed (work K J n) tree) := by
  let r := (n : ZMod 11)
  have l : Probe.Linked C A e (f ∘ PC.localKey r) (next f go r) :=
    fun p => h (.localKey r p)
  rw [← grade_eq K J] at out
  have right := wide_run h hk odd pos room size stored src r (observed K J n) out
  rw [work,timed_add]
  exact Probe.engine l hk odd pos room size stored src Fork.small Fork.payload.2.2.2.1 right

theorem run [NeZero n] (h : Linked C A e f go) (hk : 8≤K)
    (ho : Odd n) (big : 209<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K) (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (out : Runs C (go (fails K J n)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (begin K)) w (stack (Trim.frame A.raw J n x) a) b
      (timed (bill K J n) tree) := by
  have link : Slide.Linked C (Fork.remainder A (codeWidth K)) (f ∘ PC.count)
      (route f go ∘ Prod.fst) := fun p => h (.count p)
  rw [bill,timed_add]
  apply Fork.stream (go:=route f go) link src (by omega)
  rw [route,low_mod,low_fac]
  by_cases z : n%2^K=1
  · rw [decide_eq_true z,ite_eq_left rfl,ite_eq_left z]
    exact slow h hk ho (by omega) room size stored src out
  · rw [ite_eq_right z,ite_eq_right (mt (decide_eq_true_eq.mp) z)]
    rw [early ho big size z] at out
    exact out

def program (A : Adapter I K (5*K+1) m) (e : Wire K) (exit : Bool → S) (L : S → Cmd S) :
    PC K ⊕ S → Cmd (PC K ⊕ S)
  | .inl p => code A e Sum.inl (Sum.inr ∘ exit) p
  | .inr s => embed Sum.inr (L s)

theorem raw [NeZero n] (e : Wire K) (hk : 8≤K) (ho : Odd n) (big : 209<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (out : Runs C (go (fails K J n)) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e go C) (.inl (begin K)) w (stack (Trim.frame A.raw J n x) a) b
      (timed (bill K J n) tree) :=
  run (f:=Sum.inl) (go:=Sum.inr ∘ go) (fun _ => rfl) hk ho big room size stored src
    (relocate (L:=program A e go C) Sum.inr (fun _ => rfl) out)

end BitRace.PowerClass.Stretch.Sparse.Descend.Fast

import BitRace.Replay.StretchFuse

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Quick
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n m : ℕ} {I : Type} {A : Adapter I K (5*K+1) m}
    {C : S → Cmd S} {go : Bool → S} {w a b : Bits}

abbrev Cases (K : ℕ) (S : Type) := Bool × (Fast.PC K ⊕ (Unit ⊕ S))

def scene (A : Adapter I K (5*K+1) m) (e : Wire K) (go : Bool → S) (C : S → Cmd S) :=
  keyed (fun z => Fast.program A e (Tunnel.send go z) (Tunnel.tail C))

def enter (K : ℕ) (S : Type) (z : Bool) : Cases K S :=
  (z,.inl (Fast.begin K))

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Cases K S)) := ⟨inferInstance⟩

def signal (K J n : ℕ) [NeZero n] := Fast.fails K J n

def cost (K J n t : ℕ) [NeZero n] :=
  Fast.bill K J n + if signal K J n then 0 else t

def answer (K J n : ℕ) [NeZero n] (yes : Bool) := if signal K J n then false else yes

theorem negative [NeZero n] (odd : Odd n) (hit : signal K J n=true) : ¬n.Prime :=
  Fast.sound odd hit


theorem local_step [NeZero n] (e : Wire K) (hk : 8≤K) (odd : Odd n) (pos : 209<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {yes z : Bool} {t : ℕ}
    (out : signal K J n=false → Runs C (go z) w
      (stack (Trim.frame A.raw J n x) a) b (timed t (.halt yes))) :
    Runs (scene A e go C) (enter K S z) w (stack (Trim.frame A.raw J n x) a) b
      (timed (cost K J n t) (.halt (answer K J n yes))) := by
  have back : Runs (Tunnel.tail C) (Tunnel.send go z (signal K J n)) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (if signal K J n then 0 else t) (.halt (answer K J n yes))) := by
    cases hit : signal K J n with
    | true =>
      rw [Tunnel.send,ite_eq_left rfl,ite_eq_left rfl,answer,ite_eq_left hit]
      exact .halt rfl
    | false =>
      rw [Tunnel.send,ite_eq_right (by decide : ¬false=true),ite_eq_right (by decide : ¬false=true),answer,ite_eq_right (by simp [hit])]
      exact relocate (L:=Tunnel.tail C) Sum.inr (fun _ => rfl) (out hit)
  have r := Fast.raw (go:=Tunnel.send go z) (C:=Tunnel.tail C) e hk odd pos room size stored
    src back
  rw [cost,timed_add]
  exact keyed_run (L:=fun o => Fast.program A e (Tunnel.send go o) (Tunnel.tail C)) (q:=z) r

def live (K J n : ℕ) [NeZero n] := Belt.live K J n ∧ signal K J n=false

def result (K J n : ℕ) [NeZero n] (yes : Bool) :=
  Belt.result K J n (answer K J n yes)

def clock (K J n t : ℕ) [NeZero n] := Belt.time K J n (cost K J n t)

theorem correct [NeZero n] (big : 152<2^K) (odd : Odd n) {yes : Bool}
    (rest : live K J n → (yes=true ↔ n.Prime)) :
    result K J n yes=true ↔ n.Prime := by
  apply Belt.correct big
  intro prev
  cases hit : signal K J n with
  | false =>
    rw [answer,ite_eq_right (by simp [hit])]
    exact rest ⟨prev,hit⟩
  | true =>
    rw [answer,ite_eq_left hit]
    exact iff_of_false (by decide) (negative odd hit)


end BitRace.PowerClass.Stretch.Sparse.Descend.Quick

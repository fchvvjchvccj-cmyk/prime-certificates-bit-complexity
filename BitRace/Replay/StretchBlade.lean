import BitRace.Replay.StretchProbeBody

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Blade
open Wheel Replay Exchange Nineteen Fork
variable {S T U : Type} {K J x n m : ℕ} {I : Type} {A : Adapter I K (5*K+1) m}
    {C : S → Cmd S} {go : Bool → S} {w a b : Bits}

abbrev Cases (K : ℕ) (S : Type) := Bool × (Probe.PC K 15 ⊕ (Unit ⊕ S))

def scene (A : Adapter I K (5*K+1) m) (e : Wire K) (go : Bool → S) (C : S → Cmd S) :=
  keyed (fun z => Probe.program A e 15 (Tunnel.send go z ∘ Prod.snd) (Tunnel.tail C))

def enter (K : ℕ) (S : Type) (z : Bool) : Cases K S :=
  (z,.inl (Probe.emit K 15 (word small.reverse).reverse))

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Cases K S)) := ⟨inferInstance⟩

def signal (K J n : ℕ) [NeZero n] := partialHit K J n (Seek.seed K J n true) (nat small)

def cost (K J n t : ℕ) [NeZero n] :=
  Probe.cost K J small + if signal K J n then 0 else t

def answer (K J n : ℕ) [NeZero n] (yes : Bool) := if signal K J n then false else yes

theorem negative [NeZero n] (odd : Odd n) (hit : signal K J n=true) : ¬n.Prime :=
  Descend.negative odd hit


theorem local_step [NeZero n] (e : Wire K) (hk : 8≤K) (odd : Odd n) (pos : 1<n)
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
  have left := payload.2.2.2.1
  have r := Probe.raw (go:=Tunnel.send go z ∘ Prod.snd) (C:=Tunnel.tail C) e hk odd pos room size stored
    src small left back
  rw [cost,timed_add]
  exact keyed_run (L:=fun o => Probe.program A e 15 (Tunnel.send go o ∘ Prod.snd) (Tunnel.tail C)) (q:=z) r

def live (K J n : ℕ) [NeZero n] := Tunnel.live K J n ∧ signal K J n=false

def result (K J n : ℕ) [NeZero n] (yes : Bool) :=
  Tunnel.result K J n (answer K J n yes)

def clock (K J n t : ℕ) [NeZero n] := Tunnel.clock K J n (cost K J n t)

theorem correct [NeZero n] (big : 152<2^K) (odd : Odd n) {yes : Bool}
    (rest : live K J n → (yes=true ↔ n.Prime)) :
    result K J n yes=true ↔ n.Prime := by
  apply Tunnel.correct big odd
  intro prev
  cases hit : signal K J n with
  | false =>
    rw [answer,ite_eq_right (by simp [hit])]
    exact rest ⟨prev,hit⟩
  | true =>
    rw [answer,ite_eq_left hit]
    exact iff_of_false (by decide) (negative odd hit)


end BitRace.PowerClass.Stretch.Sparse.Descend.Blade

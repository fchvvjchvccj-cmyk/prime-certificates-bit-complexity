import RaceFeedPacked

/-! 合并帧从读入到双零判定、证书读尾与停机。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

open LucasSweep (Codec)
abbrev Machine (K : ℕ) := Addr State (LucasSweep.bits K) K Bool
def ticks (K N : ℕ) := bill (LucasSweep.bits K) K N

variable {K N n x y X Y k : ℕ} {s : Mode} (e : Full K) (d : Codec K)

def table : Machine K → Cmd (Machine K) := program e (read e d) id (fun v => .halt v)

theorem finite (K : ℕ) (s : Mode) :
    ∃ k, ∃ j : Replay.Addr (Machine K) ≃ Fin (k+1), j (active (entry (s,true)))=0 :=
  Replay.addresses (S:=Machine K) (entry (s,true))

theorem halt (u a b : Bits) (rel : Rel x y n X Y s)
    (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N) (hx : X<2*n) (hy : Y<2*n) :
    Runs (table e d) (entry (s,true)) u (stack (packed d N x y n) a) b
      (timed (ticks K N) (.halt (Narrow.hit n X Y))) := by
  apply fused e (read e d) id (fun v => .halt v) _ _ (length d _ _ _ _) (layout e d rel N)
    hN ho hR hx hy
  intro z _
  exact .halt rfl

section
variable {S : Type} {P : S → Cmd S} {q : S} {u a b : Bits} {v : Bool} {t : ℕ}
  (j : Replay.Addr S ≃ Fin (k+1))

theorem ver (r : Runs P q u a b (timed t (.halt v))) (c : Bits) (fuel : ℕ) :
    loop (compile j P false) false fuel (j (active q)) u c a b [] =
      if t+2≤fuel then some (v && c.isEmpty,[]) else none := by
  rw [r.ver j,timed_time,(Hardware.answer _ _ _).1]
  simp only [Replay.Tree.time,show 1+t+1=t+2 by omega]

theorem gen (r : Runs P q u a b (timed t (.halt v))) (o : Bits) (fuel : ℕ) :
    loop (compile j P true) true fuel (j (active q)) u [] a b o =
      if t+1≤fuel then some (v,o.reverse) else none := by
  rw [r.gen j (Hardware.answer _ _ []).2,timed_time,(Hardware.answer _ _ _).1]
  simp [Replay.Tree.time,Nat.add_comm]
end

theorem saved (K : ℕ) (hN : 0<N) : ticks K N+K*N=Mont.bill K N := by
  unfold ticks bill leftCost LucasMove.price LucasSweep.bits Mont.bill cost MulDigit.width
  rw [show N=N-1+1 by omega]
  simp only [Nat.add_sub_cancel]
  ring

end BitRace.OrbitEnd.Feed

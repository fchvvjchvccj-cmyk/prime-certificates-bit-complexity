import RaceFeedAlign

/-! 两个独立三轨入口，直接接到融合程序的控制表。
    只在两栈顶各有同列数、同模数的合法内部帧时使用。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

namespace Zip
open LucasSweep (Codec bits ready)

variable {K N n x y X Y k : ℕ} {s : Mode} (e : Full K) (d : Codec K)

theorem zipReady (N x y n : ℕ) :
    List.zipWith (merge d) (ready d N x n) (ready d N y n)=packed d N x y n := by
  induction N generalizing x y n with
  | zero => rfl
  | succ N ih =>
    simp only [ready,List.zipWith_cons_cons,packed,ih,merge,Equiv.symm_apply_apply]

theorem len (N x n : ℕ) : (ready d N x n).length=N := by
  induction N generalizing x n with
  | zero => rfl
  | succ N ih => simp [ready,ih]

abbrev Machine (K : ℕ) := Addr Feed.State (bits K) K (State K ⊕ Bool)
def path (z : State K) : Machine K := .inr (.inr (.inl z))
def done (v : Bool) : State K ⊕ Bool := .inr v

def tail (s : Mode) : State K ⊕ Bool → Cmd (Machine K)
  | .inl z => code d path (entry (s,true)) z
  | .inr v => .halt v

def table (s : Mode) : Machine K → Cmd (Machine K) :=
  program e (read e d) done (tail d s)

theorem finite (K : ℕ) :
    ∃ k, ∃ j : Replay.Addr (Machine K) ≃ Fin (k+1), j (active (path .begin))=0 :=
  Replay.addresses (S:=Machine K) (path .begin)

def time (K N : ℕ) := cost K N+ticks K N

theorem halt (u a b : Bits) (rel : Rel x y n X Y s) (hN : 0<N) (ho : Odd n)
    (hR : 4*n≤(2^K)^N) (hx : X<2*n) (hy : Y<2*n) :
    Runs (table e d s) (path .begin) u (stack (ready d N x n) a) (stack (ready d N y n) b)
      (timed (time K N) (.halt (Narrow.hit n X Y))) := by
  have wire : ∀ z, table e d s (path z)=code d path (entry (s,true)) z := fun _ => rfl
  have hl := (len d N x n).trans (len d N y n).symm
  rw [time,timed_add,←congrArg (cost K) (len d N x n)]
  apply align wire _ _ hl
  rw [zipReady]
  apply fused e (read e d) done (tail d s) _ _ (length d _ _ _ _) (Feed.layout e d rel N)
    hN ho hR hx hy
  intro z _
  exact .halt rfl

theorem run {w : Joint.Cert} (u a b : Bits) (hN : 0<N) (hR : 4*n≤(2^K)^N)
    (p : readySix w n=true) (v : Inputs w n x y s) :
    Runs (table e d s) (path .begin) u (stack (ready d N x n) a) (stack (ready d N y n) b)
      (timed (time K N) (.halt (w.run n))) := by
  obtain ⟨X,Y,r,o,hx,hy,h⟩ := valid p v
  rw [←h]
  exact halt e d u a b r hN o hR hx hy

end Zip
end BitRace.OrbitEnd.Feed

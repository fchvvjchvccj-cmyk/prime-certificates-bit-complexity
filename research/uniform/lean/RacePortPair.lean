import RacePortMove

/-! 从 A 栈连续两份缩放迹出发。先将顶部一份保序送到 B，再改写露出的第二份。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

noncomputable section
variable (d : Codec K)

abbrev Double (K N : ℕ) := PC K N (PC K N (Stream.State K))

def pair (N : ℕ) : Double K N → Cmd (Double K N) :=
  machine d (single d true adjust) (machine d (single d false adjust)
    (Stream.machine d) (Stream.initial K none)) (initial d N (Stream.State K))

def pairCost (K N : ℕ) := fee K N+(fee K N+Stream.time K N)

theorem pairRun (hN : 0<N) (hr : 4*n≤(2^K)^N) (p : readySix w n=true)
    (v : traces w n=[x,y]) (hx : X<2*n) (hy : Y<2*n)
    (ex : X ≡ (2^K)^N*x [MOD n]) (ey : Y ≡ (2^K)^N*y [MOD n]) :
    Runs (pair d N) (initial d N (PC K N (Stream.State K))) u
      (stack (ready d N Y n) (stack (ready d N X n) a)) b
      (timed (pairCost K N) (.halt (w.run n))) := by
  obtain ⟨hn,ho,_,_,_⟩ := tracePair p v
  have pos : 0<n := by omega
  have h1 := shiftLt pos ((2^K)^N) X
  have h2 := shiftLt pos ((2^K)^N) Y
  rw [pair,pairCost,timed_add,timed_add]
  apply prepare d _ _ true pos hr hy
  simp only [placed,ite_true,List.append_assoc,List.singleton_append]
  apply prepare d _ _ false pos hr hx
  simp only [placed,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.singleton_append]
  rw [←corrected p v ex ey]
  exact Stream.halt d _ _ _ (s:=none) ⟨rfl,rfl⟩ hN ho hr (by omega) (by omega)

theorem pairLoop {k : ℕ} (j : Replay.Addr (Double K N) ≃ Fin (k+1))
    (hN : 0<N) (hr : 4*n≤(2^K)^N) (p : readySix w n=true)
    (v : traces w n=[x,y]) (hx : X<2*n) (hy : Y<2*n)
    (ex : X ≡ (2^K)^N*x [MOD n]) (ey : Y ≡ (2^K)^N*y [MOD n]) (c : Bits) (t : ℕ) :
    loop (compile j (pair d N) false) false t (j (active (initial d N _))) u c
      (stack (ready d N Y n) (stack (ready d N X n) a)) b [] =
    if pairCost K N+2≤t then some (w.run n && c.isEmpty,[]) else none :=
  ver j (pairRun d hN hr p v hx hy ex ey) c t

end
end BitRace.OrbitEnd.Feed.Port

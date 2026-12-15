import RacePortRoot

/-! 同源分路的完整读写时钟，门不通过时不写任何帧。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

noncomputable section
variable (d : Codec K) (W : Recipe)

def loadCost (K N : ℕ) := 3*(span K N+1)

theorem direct (M : S → Cmd S) (q : S) (hz : X<(2^K)^N) (hn : n<(2^K)^N)
    (g : gate K N (bind W X n) n=true) (e : leaves (bind W X n) n=[x,y])
    (rest : Runs M q u (stack (ready d N (convert ((2^K)^N) n x) n) a)
      (stack (ready d N (convert ((2^K)^N) n y) n) b) tree) :
    Runs (machine d (root d N W) M q) (beginWrite (root d N W) q (seed K N X n)) u a b
      (timed (fee K N) tree) := by
  obtain ⟨_,side⟩ := fields d W hz hn
  obtain ⟨_,_,p,_,_,_,_⟩ := pass g
  obtain ⟨two,_,_,_,_⟩ := tracePair p ((sourced p).symm.trans e)
  have hv (v : ℕ) : convert ((2^K)^N) n v<(2^K)^N :=
    lt_trans (shiftLt (by omega : 0<n) _ _) hn
  have len (t : Bool) : ((root d N W).out t (seed K N X n)).length=span K N+1 := by
    rw [side,putLength]
  have h := writeBoth d (root d N W) M q (u:=u) (a:=a) (b:=b) (tree:=tree) (seed K N X n)
    (len false).le (len true).le (by
      rw [side,side,e]
      simpa only [Bool.false_eq_true,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.getD_some,putSeed d (hv x) hn,putSeed d (hv y) hn] using rest)
  rw [len,len,←two_mul] at h
  exact h

theorem fork (M : S → Cmd S) (q : S) (hz : X<(2^K)^N) (hn : n<(2^K)^N)
    (g : gate K N (bind W X n) n=true) (e : leaves (bind W X n) n=[x,y])
    (rest : Runs M q u (stack (ready d N (convert ((2^K)^N) n x) n) a)
      (stack (ready d N (convert ((2^K)^N) n y) n) b) tree) :
    Runs (machine d (root d N W) M q) (initial d N S) u (stack (ready d N X n) a) b
      (timed (loadCost K N) tree) := by
  rw [stack,←frameSeed d hz hn,show loadCost K N = span K N + (fee K N+1) by
    unfold loadCost fee;omega,timed_add]
  apply LucasTrie.read d start false (fun _ => .inr q) (output (root d N W) M q) (seed K N X n)
  rw [timed_succ]
  apply Runs.getA (j:=fun _ => beginWrite (root d N W) q (seed K N X n))
    (by change output (root d N W) M q (.inl (seed K N X n,none)) = _;rw [output,ite_eq_left ((fields d W hz hn).1.trans g)];rfl)
  exact direct d W M q hz hn g e rest

abbrev One (K N : ℕ) := PC K N (Stream.State K)

def program (d : Codec K) (N : ℕ) (W : Recipe) : One K N → Cmd (One K N) :=
  machine d (root d N W) (Stream.machine d) (Stream.initial K none)

def answer (K N : ℕ) (w : Joint.Cert) (n : ℕ) := gate K N w n && w.run n

def cost (K N : ℕ) (ok : Bool) := if ok then loadCost K N+Stream.time K N else span K N

theorem run (hz : X<(2^K)^N) (hn : n<(2^K)^N) :
    Runs (program d N W) (initial d N (Stream.State K)) u (stack (ready d N X n) a) b
      (timed (cost K N (gate K N (bind W X n) n)) (.halt (answer K N (bind W X n) n))) := by
  rw [program,answer,cost]
  cases g : gate K N (bind W X n) n with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.false_and]
    have h := rejected d (root d N W) (Stream.machine d) (Stream.initial K none)
      (u:=u) (a:=a) (b:=b) (seed K N X n) ((fields d W hz hn).1.trans g)
    rw [frameSeed d hz hn] at h
    exact h
  | true =>
    obtain ⟨hN,hr,p,x,y,e,v⟩ := pass g
    obtain ⟨two,ho,_,_,_⟩ := tracePair p v
    have hv (z : ℕ) : convert ((2^K)^N) n z<2*n := by
      unfold convert
      have h := shiftLt (by omega : 0<n) ((2^K)^N) (((2^K)^N*z)%n)
      omega
    rw [ite_eq_left rfl,Bool.true_and,timed_add]
    apply fork d W _ _ hz hn g e
    rw [←corrected p v (Nat.mod_modEq ((2^K)^N*x) n) (Nat.mod_modEq ((2^K)^N*y) n)]
    exact Stream.halt d _ _ _ (s:=none) ⟨rfl,rfl⟩ hN ho hr (hv x) (hv y)

end
end BitRace.OrbitEnd.Feed.Port

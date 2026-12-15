import RacePortWrite

/-! 标准三轨帧的保序换栈与原地改写。搬运和缩放修正在同一次读写内完成。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
noncomputable section
variable (d : Codec K) (p : Plan K N) (M : S → Cmd S) (q : S)

def put (d : Codec K) (s : Seed K N) := frame d s++[false]

theorem putLength (s : Seed K N) : (put d s).length=span K N+1 := by
  simp [put,LucasTrie.frameLength]

theorem putSeed (hx : x<(2^K)^N) (hn : n<(2^K)^N) (a : Bits) :
    put d (seed K N x n)++a=stack (ready d N x n) a := by
  simp [put,frameSeed d hx hn,stack]

def single (d : Codec K) (dst : Bool) (f : Seed K N → Seed K N) : Plan K N :=
  ⟨fun _ => true,fun side s => if side=dst then put d (f s) else []⟩

def fee (K N : ℕ) := 2*(span K N+1)

def placed (dst : Bool) (M : S → Cmd S) (q : S) (u a b l : Bits) (t : Replay.Tree) :=
  Runs M q u (if dst then a else l++a) (if dst then l++b else b) t

theorem move (dst : Bool) (f : Seed K N → Seed K N) (s : Seed K N)
    (rest : placed dst M q u a b (put d (f s)) tree) :
    Runs (machine d (single d dst f) M q) (initial d N S) u (put d s++a) b
      (timed (fee K N) tree) := by
  have h := accepted d (single d dst f) M q (u:=u) (a:=a) (b:=b) (tree:=tree) s rfl
    (by cases dst <;> simp [single,putLength]) (by cases dst <;> simp [single,putLength])
    (by cases dst <;> simpa [single,placed] using rest)
  cases dst <;> simp only [single,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
    List.length_nil,putLength,Nat.add_zero] at h <;>
    simpa [single,put,fee,two_mul] using h

def adjust (s : Seed K N) := seed K N (shift ((2^K)^N) s.2.val s.1.val) s.2.val

theorem prepare (dst : Bool) (hn : 0<n) (hr : 4*n≤(2^K)^N) (hx : x<2*n)
    (rest : placed dst M q u a b
      (Sweep.layout (ready d N (shift ((2^K)^N) n x) n)++[false]) tree) :
    Runs (machine d (single d dst adjust) M q) (initial d N S) u (stack (ready d N x n) a) b
      (timed (fee K N) tree) := by
  have h1 : x<(2^K)^N := by omega
  have h2 : n<(2^K)^N := by omega
  have h3 := lt_trans (shiftLt hn ((2^K)^N) x) h2
  have e : adjust (seed K N x n)=seed K N (shift ((2^K)^N) n x) n := by
    simp [adjust,seed,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2]
  rw [←putSeed d h1 h2]
  apply move
  rw [e,put,frameSeed d h3 h2]
  exact rest

end
end BitRace.OrbitEnd.Feed.Port

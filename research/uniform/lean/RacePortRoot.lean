import RacePortPair

/-! 用一份标准帧给出共同的根 a 和模数 n。配方选取其余字段，不能改写实际读到的根。
    固定窗口内，转移表按共享树的三个输出生成两份缩放差值。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

abbrev Recipe := ℕ → Joint.Cert

def bind (W : Recipe) (a n : ℕ) : Joint.Cert := { W n with a := a }

def leaves (w : Joint.Cert) (n : ℕ) :=
  (Joint.Tree.run (w.a:ZMod n) w.t).tail.map ZMod.val

theorem sourced (p : readySix w n=true) : leaves w n=traces w n := by
  rw [readySix,Bool.and_eq_true] at p
  have h := p.1
  rw [Joint.Cert.layout,decide_eq_true_eq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,keys⟩ := h
  rw [leaves,Joint.Tree.start,keys,List.map_cons,List.tail_cons]
  simp only [List.map_map,traces,Function.comp_def]

def gate (K N : ℕ) (w : Joint.Cert) (n : ℕ) :=
  decide (0<N ∧ 4*n≤(2^K)^N) && readySix w n && decide ((leaves w n).length=2)

theorem pass (p : gate K N w n=true) :
    0<N ∧ 4*n≤(2^K)^N ∧ readySix w n=true ∧
    ∃ x y, leaves w n=[x,y] ∧ traces w n=[x,y] := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨hN,hr⟩,h⟩,l⟩ := p
  refine ⟨hN,hr,h,?_⟩
  rw [←sourced h]
  obtain ⟨x,y,e⟩ := List.length_eq_two.mp l
  exact ⟨x,y,e,e⟩

def convert (R n v : ℕ) := shift R n ((R*v)%n)

def root (d : Codec K) (N : ℕ) (W : Recipe) : Plan K N where
  ok s := gate K N (bind W s.1.val s.2.val) s.2.val
  out side s :=
    let n := s.2.val
    let zs := leaves (bind W s.1.val n) n
    let v := zs[if side then 1 else 0]?.getD 0
    put d (seed K N (convert ((2^K)^N) n v) n)

theorem fields (d : Codec K) (W : Recipe) (hx : x<(2^K)^N) (hn : n<(2^K)^N) :
    (root d N W).ok (seed K N x n)=gate K N (bind W x n) n ∧
    ∀ side, (root d N W).out side (seed K N x n)=
      put d (seed K N (convert ((2^K)^N) n
        ((leaves (bind W x n) n)[if side then 1 else 0]?.getD 0)) n) := by
  simp [root,seed,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hn]

end BitRace.OrbitEnd.Feed.Port

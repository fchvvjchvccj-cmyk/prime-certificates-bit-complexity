import LucasTrace
import LucasSix

/-! 对任意固定正长度窗口取真实轨迹的像。控制标签只用于列边界，列内读写由原 PC 执行。 -/
namespace BitRace.EF.Criterion.LucasWindowScan
open Sweep LucasSweep LucasBridge LucasPair LucasPhase
open LucasTrace (point)
variable {K : ℕ}

/-- 标记原像的两个整数仅用作有限编码。程序不可访问尚未扫描的根或模数。 -/
abbrev Label (K N : ℕ) := Fin ((2^K)^N) × Fin ((2^K)^N) × Fin N × Bool × Fin (N+1)

theorem labels (K N : ℕ) : Fintype.card (Label K N) = 2*N*(N+1)*(2^K)^(N+N) := by
  simp only [Label,pow_add,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

variable (N : ℕ) (D : Driver K) (e : Full K) (d : Codec K) (m : Mode)

def decode (a : Label K N) : D.Payload :=
  let (x,n,i,b,j) := a
  let l := LucasSweep.input e d N x n i
  let q : LucasThin.Control K := (phase K N x i m,none,none)
  let z := walk (LucasBridge.engine d m false) q (l.take D.len)
  point (D.run d m) (D.beginAt d m z.2 z.1) (l.drop D.len) b j

variable [NeZero N]

noncomputable abbrev window : Kernel K where
  len := D.len
  Payload := Label K N
  beginAt d m l q := LucasTrace.pack (decode N D e d m) default (D.beginAt d m l q)
  run d m b := LucasTrace.rule (decode N D e d m) default (D.run d m b)
  unload d m z := D.unload d m (decode N D e d m z)

theorem coversWindow (hh : D.len ≤ N) : (window N D e).Covers e d N := by
  intro m x n i hx hn hi l
  let q : LucasThin.Control K := (phase K N x i m,none,none)
  let z := walk (LucasBridge.engine d m false) q (l.take D.len)
  let p := D.beginAt d m z.2 z.1
  let r := l.drop D.len
  have hl : l.length = N := by
    unfold l LucasSweep.input
    split
    · exact LucasCache.size _ _ _ _
    · rw [Mont.frame,List.length_map,MulDigit.length_rows]
  have seen (b : Bool) (j : ℕ) (hj : j ≤ r.length) :
      point (D.run d m) p r b j ∈ Set.range (decode N D e d m) := by
    have lt : j < N+1 := by unfold r at hj; rw [List.length_drop,hl] at hj;omega
    exact ⟨(⟨x,hx⟩,⟨n,hn⟩,⟨i,hi⟩,b,⟨j,lt⟩),rfl⟩
  have sim := LucasTrace.round (decode N D e d m) default (D.run d m) p r seen
  have eq := congrArg (fun t => (D.unload d m t.1,t.2)) sim
  exact eq.trans (D.covers e d hh m x n i hx hn hi)

/-- 九列版本沿用原接口。 -/
abbrev Token (K : ℕ) := Label K 9

theorem tokens (K : ℕ) : Fintype.card (Token K) = 180*(2^K)^18 := labels K 9

noncomputable abbrev compact := window 9 D e

theorem covers (hh : D.len ≤ 9) : (compact D e).Covers e d 9 :=
  coversWindow 9 D e d hh

abbrev Seven (K : ℕ) := Col K × LucasSix.Six K

def run (d : Codec K) (m : Mode) (dir : Bool) : Rule (Seven K) (bits K) := fun p c =>
  let y := LucasSix.run d m dir p.2 c
  ((p.1,y.1),y.2)

private theorem carry (dir : Bool) (v z : Col K) (p : LucasLive.Payload K) (l : List (Col K)) :
    walk (run d m dir) (v,z,p) l =
      let y := walk (LucasLive.run d m dir) p l
      ((v,z,y.1),y.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [walk,run,LucasSix.run,ih]

abbrev seven (K : ℕ) : Driver K where
  len := 7
  Payload := Seven K
  beginAt d m l q := (l.getLast?.getD (d (0,0,0,false)),(LucasSix.six K).beginAt d m l.dropLast q)
  run := run
  unload d m p := LucasLive.unloadMore [p.2.1,p.1] d m p.2.2
  correct := by
    rintro d m l ⟨s,w⟩ r hl (rfl : w = _)
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨i,_|⟨j,_|⟨z,_|⟨v,_|⟨u,l⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [both,carry]
    exact LucasLive.simulateMore [z,v] d m a b c i j s r

end BitRace.EF.Criterion.LucasWindowScan

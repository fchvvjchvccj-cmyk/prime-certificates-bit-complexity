import MultiLoad
import MultiScreen
import MultiIssue

/-! 正例从两种底数生成四行。反例各行单独通过，最后一次乘法才归零。 -/
namespace BitRace.OrbitEnd.Multi.Cases
open Credit EF.Criterion Replay Sweep LucasSweep Replay.Composite.ShapeTest.Power

abbrev p := 2147483647
def plan : List Row := [⟨2,0,0⟩,⟨3,1,0⟩,⟨7,0,0⟩,⟨31,0,0⟩]
def rows := plan.map (issue p 3 19)

theorem generated : rows=[⟨2,0,2147483646⟩,⟨3,1,765383222⟩,⟨7,0,1752599774⟩,⟨31,0,1024⟩] := by
  simp only [rows,plan,List.map_cons,List.map_nil,issue,List.cons.injEq,Row.mk.injEq]
  decide +kernel

theorem individual : Joint.power (3:ZMod p) ((p-1)/3)=1 ∧
    Joint.power (19:ZMod p) ((p-1)/2)=1 := by decide +kernel

theorem data : (∀ r ∈ rows, GoodRow p r) ∧ mass rows=3906 ∧
    (seed (mass rows)).points=23 ∧ pass p rows=true := by
  rw [generated]
  unfold GoodRow
  decide +kernel

theorem prime : Nat.Prime p := by
  have h := data
  have a : Anchor p (mass rows) := anchor (by decide) (by rw [h.2.1];decide) h.1
    (of_decide_eq_true h.2.2.2)
  have c : clear (ones 31) (2^6)=true := by decide +kernel
  apply lowThreshold (by decide : 3≤31) (by decide) a (L:=[]) (by simp [Good,Ordered])
    (by simp) c
  change 31≤(seed (mass rows)).points+0+(6+2)
  rw [h.2.2.1]

def split : List Row := [⟨2,0,3564⟩,⟨3,0,346⟩,⟨11,0,156⟩]

theorem late : Ready 3565 1 split [] ∧ (∀ r ∈ split, dropAt 3565 r≠0) ∧
    pass 3565 (split.take 2)=true ∧ pass 3565 split=false := by
  refine ⟨⟨by decide,by decide,by decide,?_,by simp [Good,Ordered],by simp,by decide⟩,?_⟩
  · unfold GoodRow split;decide +kernel
  · unfold split;decide +kernel

theorem impossible : ¬Common 3565 split := by
  intro h
  have ok := late.1.2.2.2.1
  have y : pass 3565 split=true := decide_eq_true ((same (by decide) ok).mpr h)
  rw [late.2.2.2] at y
  contradiction

theorem loadedWin (d : Codec 16) :
    let A := stack (ready d 3 2147483645 p) []
    let B := stack (ready d 3 1513477734 p) (tape d 3 p [] [1752599773,1023])
    ∃ k, ∃ j : Replay.Addr (Prefix B (Prefix A (Control 16))) ≃ Fin (k+1),
      j (active (beginAt 16 A B))=0 ∧ ∀ u c t,
      loop (compile j (full d A B) false) false t 0 u c [] [] [] =
        if 6501 ≤ t then some (c.isEmpty,[]) else none := by
  have rep := canonical (by decide : 0<p) rows
  have eq : rows.map (fun r => (dropAt p r).val) =
      [2147483645,1513477734,1752599773,1023] := by rw [generated];decide +kernel
  rw [eq] at rep
  obtain ⟨k,j,e,v⟩ := prepaid d (by decide : 0<3) (by decide) (by decide) rep
  refine ⟨k,j,e,fun u c t => ?_⟩
  specialize v u c t
  rw [data.2.2.2,Bool.true_and] at v
  exact v

theorem loadedLoss (d : Codec 16) :
    let A := stack (ready d 1 3563 3565) []
    let B := stack (ready d 1 345 3565) (tape d 1 3565 [] [155])
    ∃ k, ∃ j : Replay.Addr (Prefix B (Prefix A (Control 16))) ≃ Fin (k+1),
      j (active (beginAt 16 A B))=0 ∧ ∀ u c t,
      loop (compile j (full d A B) false) false t 0 u c [] [] [] =
        if 669 ≤ t then some (false,[]) else none := by
  have rep := canonical (by decide : 0<3565) split
  have eq : split.map (fun r => (dropAt 3565 r).val) = [3563,345,155] := by decide +kernel
  rw [eq] at rep
  obtain ⟨k,j,e,v⟩ := prepaid d (by decide : 0<1) (by decide) (by decide) rep
  refine ⟨k,j,e,fun u c t => ?_⟩
  specialize v u c t
  rw [late.2.2.2,Bool.false_and] at v
  exact v

end BitRace.OrbitEnd.Multi.Cases

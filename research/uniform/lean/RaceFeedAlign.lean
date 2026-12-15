import RaceFeedZip

namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

namespace Zip
open LucasSweep (Codec bits ready)
open LucasMove (Cursor price)
variable {K : ℕ} {S : Type} {d : Codec K} {i : State K → S} {exit : S}
  {P : S → Cmd S} {a b u : Bits} {tree : Replay.Tree}
  (h : ∀ s, P (i s)=code d i exit s)
include h

theorem one (l : List (Column3 K)) (x y : Column3 K)
    (r : Runs P (i .poll) u (stack (l++[merge d x y]) a.tail) b tree) :
    Runs P (i .poll) u (stack l (x.val++a)) (true::(y.val++b))
      (timed (turnCost K l.length) tree) := by
  have hr := restore h l (merge d x y) r
  let v := (d.symm y).1
  have ha : ∀ z, P (i (.fromA v z))=Single.read false (fun t => i (.fromA v t)) (onA d i v) z :=
    fun z => h (.fromA v z)
  have hb : ∀ z, P (i (.fromB z))=Single.read true (fun t => i (.fromB t)) (onB d i) z :=
    fun z => h (.fromB z)
  have hc : ∀ z, P (i (.out z))=LucasMove.code false id (fun y _ => y)
      (fun t => i (.out t)) (fetchA d i) z := fun z => h (.out z)
  rw [turnCost,timed_add,timed_add (bits K),timed_add (price _ _ l.length),timed_add (bits K)]
  apply Runs.getB (j:=fun o => if o.getD false then fetchB d i else exit) (h .poll)
  apply Single.take (a:=b) (b:=stack l (x.val++a)) (u:=u) (tree:=timed _ _) hb y
  apply LucasMove.move (a:=x.val++a) (b:=b) (u:=u) (tree:=timed _ _) hc v l
  have eq : l.foldl (fun y _ => y) v=v := by
    clear hr r
    induction l <;> simp_all only [List.foldl_nil,List.foldl_cons]
  rw [List.map_id,eq]
  apply Single.take (a:=a) (b:=stack (Sweep.flip l) b) (u:=u) (tree:=timed _ _) ha x
  exact hr

def costFrom (K : ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | N+1 => turnCost K j+costFrom K (j+1) N

def cost (K N : ℕ) := 2+costFrom K 0 N

theorem pair (l X Y : List (Column3 K)) (hl : X.length=Y.length)
    (r : Runs P exit u (stack (l++List.zipWith (merge d) X Y) a) b tree) :
    Runs P (i .poll) u (stack l (stack X a).tail) (stack Y b)
      (timed (costFrom K l.length X.length) tree) := by
  induction X generalizing l Y with
  | nil =>
    cases Y with
    | cons => simp at hl
    | nil =>
      simp only [List.zipWith_nil_right,List.append_nil] at r
      rw [List.length_nil,costFrom,timed_succ]
      exact Runs.getB (j:=fun o => if o.getD false then fetchB d i else exit) (h .poll) r
  | cons x X ih =>
    cases Y with
    | nil => simp at hl
    | cons y Y =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at hl
      have t := ih (l++[merge d x y]) Y hl (by simpa using r)
      simp only [List.length_append,List.length_cons,List.length_nil] at t
      rw [List.length_cons,costFrom,timed_add]
      have eq (x : Column3 K) (v : List (Column3 K)) (s : Bits) :
          stack (x::v) s=true::(x.val++stack v s) := by simp [stack,Sweep.layout]
      rw [eq,eq,List.tail_cons]
      exact one h l x y t

theorem align (X Y : List (Column3 K)) (hl : X.length=Y.length)
    (r : Runs P exit u (stack (List.zipWith (merge d) X Y) a) b tree) :
    Runs P (i .begin) u (stack X a) (stack Y b) (timed (cost K X.length) tree) := by
  rw [cost,timed_add,timed_succ,timed_succ]
  apply Runs.getA (j:=fun _ => i .seed) (h .begin)
  apply Runs.putA (h .seed)
  exact pair h [] X Y hl r

end Zip
end BitRace.OrbitEnd.Feed

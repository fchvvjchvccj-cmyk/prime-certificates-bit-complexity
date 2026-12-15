import RaceFeedBuffer

/-! A 栈为已配对前缀和第一份 ready，B 栈为第二份 ready。
    每轮先从 B 取一列，再暂移前缀，配对后按原顺序放回 A。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

namespace Zip
open LucasSweep (Codec bits)
open LucasMove (Cursor price)

noncomputable section
inductive State (K : ℕ) where
  | begin
  | seed
  | poll
  | fromB (l : Buffer (bits K))
  | out (p : Cursor (Digit K) (bits K) (bits K))
  | fromA (y : Digit K) (l : Buffer (bits K))
  | skip (c : Column3 K)
  | write (l : Buffer (bits K))
  | back (p : Cursor Unit (bits K) (bits K))
  deriving Fintype
end

variable {K : ℕ} {S : Type} (d : Codec K) (i : State K → S) (exit : S)

def onB (c : Column3 K) := i (.out (.begin (d.symm c).1))
def onA (y : Digit K) (c : Column3 K) :=
  let (x,n,_,_) := d.symm c
  i (.skip (d (x,n,y,false)))

def fetchA (y : Digit K) := Single.pick (fun l => i (.fromA y l)) (onA d i y) []
def fetchB := Single.pick (fun l => i (.fromB l)) (onB d i) []

def code : State K → Cmd S
  | .begin => .getA (fun _ => i .seed)
  | .seed => .putA false (i .poll)
  | .poll => .getB (fun o => if o.getD false then fetchB d i else exit)
  | .fromB l => Single.read true (fun z => i (.fromB z)) (onB d i) l
  | .out p => LucasMove.code false id (fun y _ => y) (fun z => i (.out z)) (fetchA d i) p
  | .fromA y l => Single.read false (fun z => i (.fromA y z)) (onA d i y) l
  | .skip c => .getA (fun _ => i (.write ⟨c.val,c.property.le⟩))
  | .write l => Single.write (fun z => i (.write z)) (i (.back (.begin ()))) l
  | .back p => LucasMove.code true id (fun q _ => q) (fun z => i (.back z)) (fun _ => i .poll) p

def merge (x y : Column3 K) :=
  let (v,n,_,_) := d.symm x
  d (v,n,(d.symm y).1,false)

def turnCost (K j : ℕ) :=
  1+(bits K+(price (bits K) (bits K) j+(bits K+(1+
    ((bits K+1)+price (bits K) (bits K) (j+1))))))

variable {d i exit} {P : S → Cmd S} {a b u : Bits} {tree : Replay.Tree}
  (h : ∀ s, P (i s)=code d i exit s)
include h

theorem restore (l : List (Column3 K)) (c : Column3 K)
    (r : Runs P (i .poll) u (stack (l++[c]) a.tail) b tree) :
    Runs P (i (.skip c)) u a (stack (Sweep.flip l) b)
      (timed (1+((bits K+1)+price (bits K) (bits K) (l.length+1))) tree) := by
  have hc : ∀ s, P (i (.back s))=LucasMove.code true id (fun q _ => q)
      (fun z => i (.back z)) (fun _ => i .poll) s := fun s => h (.back s)
  have hr := LucasMove.move (a:=b) (b:=a.tail) (u:=u) (tree:=tree) hc () (Sweep.flip (l++[c]))
  simp only [LucasMove.runs,ite_true,List.map_id,Sweep.flip_flip,flip_length,List.length_append,
    List.length_cons,List.length_nil] at hr
  have hx : Sweep.flip (l++[c])=revCol c :: Sweep.flip l := by simp [Sweep.flip]
  have rest := hr r
  rw [hx] at rest
  rw [timed_add, timed_add (bits K+1)]
  apply Runs.getA (j:=fun _ => i (.write ⟨c.val,c.property.le⟩)) (h (.skip c))
  have hw : ∀ z, P (i (.write z))=Single.write (fun t => i (.write t)) (i (.back (.begin ()))) z :=
    fun z => h (.write z)
  have hs := Single.push (a:=a.tail) (b:=stack (Sweep.flip l) b) (u:=u) hw c.val c.property.le
    (tree:=timed (price (bits K) (bits K) (l.length+1)) tree)
  simp only [c.property] at hs
  apply hs
  simpa only [stack,Sweep.layout,revCol,List.cons_append,List.append_assoc] using rest

end Zip
end BitRace.OrbitEnd.Feed

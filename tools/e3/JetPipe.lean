import tools.e3.DuoDeadline

/-! 在一次正向扫描中串接两个更新器，再预演下一次更新的四种比较输入。回程只翻转列。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (Dual width left right mode gap rows row_length stack_length dual rule xval yval saved
  reset fresh Reset col count_eq countTime prepared Load loader pair hit low)
open FactorGate (bitTest rem rem_step rem_bound)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Flags := Bool × Bool
def flags (q : Dual) : Flags := (decide (q.a.cmp ≠ .less),decide (q.v.cmp ≠ .less))
def beginAt (m : Bool) (a : Flags) := dual m a.1 a.2

structure Pipe where
  a : Dual
  v : Dual
  future : Flags → Dual
  deriving Fintype

def pipe (m : Bool) (a v : Flags) : Pipe := ⟨beginAt m a,beginAt m v,beginAt m⟩

def compose : Rule Pipe 6 := fun q c =>
  let a := rule q.a c
  let v := rule q.v a.2
  (⟨a.1,v.1,fun i => (rule (q.future i) v.2).1⟩,v.2)

theorem series (cs : List (Column 6)) (q : Pipe) :
    let first := walk rule q.a cs
    let second := walk rule q.v first.2
    walk compose q cs =
      (⟨first.1,second.1,fun i => (walk rule (q.future i) second.2).1⟩,second.2) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    simp only [walk,ih,compose]

def state (s b d h f : ℕ) := rows s b d h (xval b h d) (yval h d) f
def bitsAt (b h d : ℕ) : Flags :=
  (bitTest (left b h) (xval b h d),bitTest (right h) (yval h d))
def done (b h d : ℕ) := decide (xval b h d=0 ∨ yval h d=0)
def zero (q : Dual) := q.a.zero || q.v.zero

theorem frame (hb : b < 2^s) (hd : d < b) (bh : b ≤ h) (hh : 2*right h < 2^s) (f : ℕ) :
    let w := walk rule (beginAt (mode b) (bitsAt b h d)) (state s b d h f)
    w.2=state s b (d+1) h f ∧ w.1.a.same=decide (b=d+1) ∧
    zero w.1=done b h (d+1) ∧ flags w.1=bitsAt b h (d+1) ∧ w.1.m=mode b := by
  have info := DuoGate.trip s b d h (rem (left b h) d) (rem (right h) d) f hb hd bh hh
    (rem_bound _ _) (rem_bound _ _)
  simp only [both,walk_back,Sweep.flip_flip] at info
  simp only [act,Bool.false_eq_true,ite_false] at info
  rw [rem_step,rem_step] at info
  refine ⟨info.1,?_,?_,Prod.ext info.2.2.2.2.1 info.2.2.2.2.2,DuoGate.steady _ _⟩
  · rw [Bool.eq_iff_iff,decide_eq_true_eq];exact info.2.1
  · rw [zero,done,Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq]
    exact or_congr info.2.2.1 info.2.2.2.1

def preview (q : Pipe) := q.future (flags q.v)

theorem parallel (hb : b < 2^s) (hd : d+1 < b) (bh : b ≤ h) (hh : 2*right h < 2^s) (f : ℕ) :
    let w := both (act compose) (pipe (mode b) (bitsAt b h d) (bitsAt b h (d+1))) (state s b d h f)
    w.2=state s b (d+2) h f ∧ w.1.v.a.same=decide (b=d+2) ∧
    zero w.1.v=done b h (d+2) ∧ flags w.1.v=bitsAt b h (d+2) ∧ w.1.v.m=mode b ∧
    (d+2 < b → (preview w.1).a.same=decide (b=d+3) ∧ flags (preview w.1)=bitsAt b h (d+3)) := by
  have a := frame hb (show d < b by omega) bh hh f
  have v := frame hb hd bh hh f
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false,series,pipe,a.1,v.1]
  refine ⟨trivial,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,fun lt => ?_⟩
  have w := frame hb lt bh hh f
  simp only [preview,v.2.2.2.1]
  exact ⟨w.2.1,w.2.2.2.1⟩

end BitRace.Replay.Composite.JetGate

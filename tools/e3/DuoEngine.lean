import tools.e3.DuoLoad

/-! 单次往返同时判断两个余数，任一为零就拒绝。仅最后一轮重建全一串。 -/
namespace BitRace.Replay.Composite.DuoGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

inductive Place where
  | init | scan (last on m neg neg' : Bool) | clear (y : Bool)
  deriving Fintype

abbrev Core (S : Type) := PC Reset 6 ⊕ (Bool × Bool × PC Dual 6) ⊕ Place ⊕ Bool ⊕ S

def enter : Place → Core S
  | .init => .inl (.enter false reset)
  | .scan last on m neg neg' => .inr (.inl (last,on,.enter false (dual m neg neg')))
  | .clear y => .inr (.inr (.inr (.inl y)))

def start : PC Reset 6 → Core S
  | .done q => enter (.scan q.last (decide (q.seen.val=11)) q.m false false)
  | pc => .inl pc

def stop (last on zero : Bool) : Place :=
  if on && zero then .clear true else if last then .clear false else .init

def jump (last on : Bool) (q : Dual) : Place :=
  if q.a.same then stop last on (q.a.zero || q.v.zero)
  else .scan last on q.m (decide (q.a.cmp ≠ .less)) (decide (q.v.cmp ≠ .less))

def link (last on : Bool) : PC Dual 6 → Core S
  | .done q => if last then .inr (.inr (.inl (jump last on q))) else enter (jump last on q)
  | pc => .inr (.inl (last,on,pc))

def core (go : Bool → S) (L : S → Cmd S) : Core S → Cmd (Core S)
  | .inl pc => command (act fresh) start pc
  | .inr (.inl (last,on,pc)) => command (act rule) (link last on) pc
  | .inr (.inr (.inl p)) => .putB true (enter p)
  | .inr (.inr (.inr (.inl y))) => .getA (fun v => match v with
    | some _ => enter (.clear y)
    | none => .inr (.inr (.inr (.inr (go y)))))
  | .inr (.inr (.inr (.inr q))) => mapped (fun s => .inr (.inr (.inr (.inr s)))) (L q)

theorem fresh_connected (go : Bool → S) : Connected (core go L) (act fresh) start := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem spin_connected (go : Bool → S) (last on : Bool) :
    Connected (core go L) (act rule) (link last on) := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem clearing (go : Bool → S) (a : Bits) (run : Runs L (go y) [] [] v tree) :
    Runs (core go L) (enter (.clear y)) [] a v (timed (a.length+1) tree) := by
  induction a with
  | nil =>
    rw [timed_succ]
    exact .getA rfl (reroute (L:=L) (core go L) (fun s => .inr (.inr (.inr (.inr s))))
      (fun _ => rfl) run)
  | cons x a ih =>
    rw [List.length_cons,timed_succ]
    exact .getA rfl ih

def saved (last : Bool) (d : ℕ) := if last then List.replicate d true else []

def xval (b h d : ℕ) := rem (left b h) d
def yval (h d : ℕ) := rem (right h) d

def atStep (last on : Bool) (b h d : ℕ) :=
  if b=d then stop last on (decide (xval b h d=0 ∨ yval h d=0))
  else Place.scan last on (mode b) (bitTest (left b h) (xval b h d))
    (bitTest (right h) (yval h d))

theorem steady (cs : List (Column 6)) (q : Dual) : (walk rule q cs).1.m=q.m := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => rw [walk];exact ih (rule q c).1

theorem iterate_one (go : Bool → S) (last on : Bool) (hb : b < 2^s) (hd : d < b)
    (bh : b ≤ h) (hh : 2*right h < 2^s)
    (run : Runs (core go L) (enter (atStep last on b h (d+1))) []
      (stack (rows s b (d+1) h (xval b h (d+1)) (yval h (d+1)) f) []) (saved last (d+1)) tree) :
    Runs (core go L) (enter (atStep last on b h d)) []
      (stack (rows s b d h (xval b h d) (yval h d) f) []) (saved last d)
      (timed (cost 6 s + last.toNat) tree) := by
  let init := dual (mode b) (bitTest (left b h) (xval b h d)) (bitTest (right h) (yval h d))
  let w := both (act rule) init (rows s b d h (xval b h d) (yval h d) f)
  have info := trip s b d h (rem (left b h) d) (rem (right h) d) f hb hd bh hh
    (rem_bound _ _) (rem_bound _ _)
  dsimp only at info
  rw [rem_step,rem_step] at info
  have same : w.1.a.same = decide (b=d+1) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq];exact info.2.1
  have zero : (w.1.a.zero || w.1.v.zero) = decide (xval b h (d+1)=0 ∨ yval h (d+1)=0) := by
    rw [Bool.eq_iff_iff,Bool.or_eq_true,decide_eq_true_eq]
    exact or_congr info.2.2.1 info.2.2.2.1
  have stable : w.1.m=mode b := by
    simp only [w,both,walk_back,Sweep.flip_flip]
    exact steady _ init
  have eq : jump last on w.1 = atStep last on b h (d+1) := by
    rw [jump,same,zero,stable,show decide (w.1.a.cmp ≠ .less)=_ from info.2.2.2.2.1,
      show decide (w.1.v.cmp ≠ .less)=_ from info.2.2.2.2.2,atStep]
    simp only [decide_eq_true_eq];rfl
  rw [atStep,ite_eq_right hd.ne',timed_add]
  rw [show cost 6 s=cost 6 (rows s b d h (xval b h d) (yval h d) f).length by rw [row_length]]
  apply both_runs (spin_connected go last on) (q:=init)
  have res : w.2=rows s b (d+1) h (xval b h (d+1)) (yval h (d+1)) f := info.1
  unfold w at eq res
  rw [res,link,eq]
  cases last
  · exact run
  · rw [saved,ite_eq_left rfl,List.replicate_succ] at run
    exact .putB rfl run

end BitRace.Replay.Composite.DuoGate

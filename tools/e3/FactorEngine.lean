import tools.e3.FactorLoad

/-! 每个模数恰做 b 次余数更新。只有末轮逐步重建输入串。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

inductive Place where
  | init | scan (last on neg : Bool) | clear (y : Bool)
  deriving Fintype

abbrev Core (S : Type) := PC Reset 5 ⊕ (Bool × Bool × PC Spin 5) ⊕ Place ⊕ Bool ⊕ S

def enter : Place → Core S
  | .init => .inl (.enter false reset)
  | .scan last on neg => .inr (.inl (last,on,.enter false (spin neg)))
  | .clear y => .inr (.inr (.inr (.inl y)))

def start : PC Reset 5 → Core S
  | .done q => enter (.scan q.last (decide (q.seen.val=9)) false)
  | pc => .inl pc

def stop (last on zero : Bool) : Place :=
  if on && zero then .clear true else if last then .clear false else .init

def jump (last on : Bool) (q : Spin) : Place :=
  if q.same then stop last on q.zero else .scan last on (decide (q.cmp ≠ .less))

def link (last on : Bool) : PC Spin 5 → Core S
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
def atStep (last on : Bool) (b h d : ℕ) :=
  if b=d then stop last on (decide (rem h d=0)) else Place.scan last on (bitTest h (rem h d))

theorem iterate_one (go : Bool → S) (last on : Bool) (hb : b < 2^s) (hd : d < b)
    (hh : 2*h < 2^s)
    (run : Runs (core go L) (enter (atStep last on b h (d+1))) []
      (stack (rows s b (d+1) h (rem h (d+1)) f) []) (saved last (d+1)) tree) :
    Runs (core go L) (enter (atStep last on b h d)) []
      (stack (rows s b d h (rem h d) f) []) (saved last d)
      (timed (cost 5 s + last.toNat) tree) := by
  have trip := spin_trip s b d h (rem h d) f hb hd hh (rem_bound _ _)
  dsimp only at trip
  rw [rem_step] at trip
  let w := both (act rule) (spin (bitTest h (rem h d))) (rows s b d h (rem h d) f)
  have eq : jump last on w.1 = atStep last on b h (d+1) := by
    have same : w.1.same = decide (b=d+1) := by rw [Bool.eq_iff_iff,decide_eq_true_eq];exact trip.2.1
    have zero : w.1.zero = decide (rem h (d+1)=0) := by rw [Bool.eq_iff_iff,decide_eq_true_eq];exact trip.2.2.1
    rw [jump,same,zero,show decide (w.1.cmp ≠ .less)=_ from trip.2.2.2,atStep]
    simp only [decide_eq_true_eq]
  rw [atStep,ite_eq_right hd.ne',timed_add]
  rw [show cost 5 s=cost 5 (rows s b d h (rem h d) f).length by rw [row_length]]
  apply both_runs (spin_connected go last on) (q:=spin (bitTest h (rem h d)))
  rw [trip.1,link]
  unfold w at eq
  rw [eq]
  cases last
  · exact run
  · rw [saved,ite_eq_left rfl,List.replicate_succ] at run
    exact .putB rfl run

end BitRace.Replay.Composite.FactorGate

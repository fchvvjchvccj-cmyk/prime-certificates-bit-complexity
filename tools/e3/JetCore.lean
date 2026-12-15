import tools.e3.JetPipe

/-! 每两轮只消费一个进度位。最后一轮每做一次真实更新就写回一位。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (Dual width left right mode gap rows row_length stack_length dual rule xval yval saved
  reset fresh Reset col count_eq countTime prepared Load loader pair hit low)
open FactorGate (bitTest rem rem_step rem_bound)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

structure Route where
  last : Bool
  on : Bool
  more : Bool
  deriving Fintype

inductive Place where
  | init (advance : Bool)
  | scan (w : Route) (m : Bool) (a v : Flags)
  | tail (w : Route) (m : Bool) (a : Flags)
  | clear (y : Bool)
  deriving Fintype

abbrev Core (S : Type) := (Bool × PC Reset 6) ⊕ (Route × PC Pipe 6) ⊕ (Route × PC Dual 6) ⊕
  (Bool × Place) ⊕ Bool ⊕ S

def seed (x : Bool) : Reset := {reset with pending := x}
def enter : Place → Core S
  | .init x => .inl (x,.enter false (seed x))
  | .scan w m a v => .inr (.inl (w,.enter false (pipe m a v)))
  | .tail w m a => .inr (.inr (.inl (w,.enter false (beginAt m a))))
  | .clear y => .inr (.inr (.inr (.inr (.inl y))))

def start (x : Bool) : PC Reset 6 → Core S
  | .done q =>
    let on := decide (q.seen.val=11)
    enter (.scan ⟨q.last,on,!on || !x⟩ q.m (false,false) (false,false))
  | pc => .inl (x,pc)

def stop (w : Route) (z : Bool) : Place :=
  if w.on && z then .clear true else if w.last then .clear false else .init w.more

def jump (w : Route) (q : Pipe) : Place :=
  if q.v.a.same then stop w (zero q.v)
  else if (preview q).a.same then .tail w q.v.m (flags q.v)
  else .scan w q.v.m (flags q.v) (flags (preview q))

def put (two : Bool) (p : Place) : Core S := .inr (.inr (.inr (.inl (two,p))))
def link (w : Route) : PC Pipe 6 → Core S
  | .done q => if w.last then put true (jump w q) else enter (jump w q)
  | pc => .inr (.inl (w,pc))
def endLink (w : Route) : PC Dual 6 → Core S
  | .done q => if w.last then put false (stop w (zero q)) else enter (stop w (zero q))
  | pc => .inr (.inr (.inl (w,pc)))

def core (go : Bool → S) (L : S → Cmd S) : Core S → Cmd (Core S)
  | .inl (x,pc) => command (act fresh) (start x) pc
  | .inr (.inl (w,pc)) => command (act compose) (link w) pc
  | .inr (.inr (.inl (w,pc))) => command (act rule) (endLink w) pc
  | .inr (.inr (.inr (.inl (two,p)))) => .putB true (if two then put false p else enter p)
  | .inr (.inr (.inr (.inr (.inl y)))) => .getA (fun v => match v with
    | some _ => enter (.clear y)
    | none => .inr (.inr (.inr (.inr (.inr (go y))))))
  | .inr (.inr (.inr (.inr (.inr q)))) => mapped (fun s => .inr (.inr (.inr (.inr (.inr s))))) (L q)

theorem fresh_connected (go : Bool → S) (x : Bool) : Connected (core go L) (act fresh) (start x) := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem spin_connected (go : Bool → S) (w : Route) :
    Connected (core go L) (act compose) (link w) := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem end_connected (go : Bool → S) (w : Route) :
    Connected (core go L) (act rule) (endLink w) := by
  intro pc h
  cases pc with
  | done q => exact (h q rfl).elim
  | _ => rfl

theorem clearing (go : Bool → S) (a : Bits) (run : Runs L (go y) [] [] v tree) :
    Runs (core go L) (enter (.clear y)) [] a v (timed (a.length+1) tree) := by
  induction a with
  | nil =>
    rw [timed_succ]
    exact .getA rfl (reroute (L:=L) (core go L) (fun s => .inr (.inr (.inr (.inr (.inr s)))))
      (fun _ => rfl) run)
  | cons x a ih =>
    rw [List.length_cons,timed_succ]
    exact .getA rfl ih

def atStep (w : Route) (b h d : ℕ) : Place :=
  if b=d then stop w (done b h d)
  else if b=d+1 then .tail w (mode b) (bitsAt b h d)
  else .scan w (mode b) (bitsAt b h d) (bitsAt b h (d+1))

theorem refreshed (s b d h r t f : ℕ) (x : Bool) (len : 2 ≤ s) :
    let w := both (act fresh) (seed x) (rows s b d h r t f)
    w.2=rows s b 0 (b+h) 0 0 (f+x.toNat) ∧
    (w.1.last=true ↔ s ≤ f+x.toNat) ∧ (w.1.seen.val=11 ↔ 11 ≤ s) ∧ w.1.m=mode b := by
  simp only [both,walk_back,Sweep.flip_flip]
  simp only [act,Bool.false_eq_true,ite_false]
  have a := DuoGate.resetting s b d h r t f (seed x)
  simp [seed,DuoGate.reset,DuoGate.peek,len] at a
  exact ⟨a.1,a.2.1,by unfold seed DuoGate.reset; rw [a.2.2.1];omega,a.2.2.2⟩

end BitRace.Replay.Composite.JetGate

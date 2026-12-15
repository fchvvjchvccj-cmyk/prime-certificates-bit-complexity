import tools.e3.ShapeDigit

/-! 复用等距筛每轮的摘要。只有全部余数相等时才能解释末轮附加判定。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def initialMode (q : Mode) (a : Digit) (d : Counter) : Mode :=
  match q with
  | .first => if d = tag 1 then .binary else .fixed (orbit d a)
  | _ => q

def endMode (q : Mode) (a : Digit) (d : Counter) : Bool :=
  match initialMode q a d with
  | .binary => smallPower a
  | .fixed b => b
  | .first => true

def nextMode (q : Mode) (a : Digit) (d : Counter) : Mode :=
  match initialMode q a d with
  | .binary => if a.val=255 then .binary else .fixed false
  | u => u

theorem single : tag t = tag 1 ↔ t=1 := by
  constructor
  · intro h
    have mod := congrArg (fun v : Counter => v.1.val) h
    have hi : (tag t).2 = false := congrArg Prod.snd h
    have lt : t < Rad := by
      by_contra! ge
      have : (tag t).2 = true := decide_eq_true ge
      exact Bool.false_ne_true (hi.symm.trans this)
    change t%Rad = 1%Rad at mod
    unfold Rad at *
    omega
  · rintro rfl;rfl

theorem normalize (q : Mode) (g t : ℕ) :
    let u := initialMode q (tag g).1 (tag t)
    u ≠ .first ∧ (allow u g t ↔ allow q g t) := by
  cases q with
  | first =>
    by_cases e : t=1
    · subst t;simp [initialMode,allow]
    · rw [initialMode,ite_eq_right (mt single.mp e)]
      simp [allow,e]
  | binary | fixed => simp [initialMode]

theorem terminal (q : Mode) (t : ℕ) (lo : g < Rad) :
    endMode q (tag g).1 (tag t) = true ↔ allow q g t := by
  obtain ⟨notFirst,e⟩ := normalize q g t
  rw [← e,endMode]
  cases he : initialMode q (tag g).1 (tag t) with
  | first => exact (notFirst he).elim
  | binary => exact final_power lo
  | fixed => exact Iff.rfl

theorem continue_mode (q : Mode) (t : ℕ) (hi : Rad ≤ g) :
    allow (nextMode q (tag g).1 (tag t)) (g/Rad) (t/Rad) ↔ allow q g t := by
  obtain ⟨notFirst,e⟩ := normalize q g t
  rw [← e,nextMode]
  cases he : initialMode q (tag g).1 (tag t) with
  | first => exact (notFirst he).elim
  | fixed => exact Iff.rfl
  | binary =>
    by_cases a : g%Rad=255
    · simp [tag,a,allow,ShapeTest.split hi]
    · simp [tag,a,allow,ShapeTest.split hi]

def extra (q : Mode) (gs : List ℕ) (t : ℕ) :=
  ∃ a, (∀ x ∈ gs, x=a) ∧ ¬allow q a t

theorem expand (q : Mode) (g t : ℕ) (gs : List ℕ) :
    extra q (g::gs) t ↔ (∀ x ∈ gs, x=g) ∧ ¬allow q g t := by
  simp [extra]

abbrev State := Bool × Mode

def assess (p : State) (s : Cursor) : State × Option Bool :=
  let a := s.1.ref.getD 0
  let v := vote p.1 s
  ((v.1,nextMode p.2 a s.2.2),
    v.2.map (fun b => b || (s.1.ok && !endMode p.2 a s.2.2)))

def rule (p : State) (xs : Rows) :=
  assess p (collect fresh (lens xs),tag 0,tag (marks xs))

def goal (p : State) (gs : List ℕ) (t : ℕ) := valid p.1 gs t ∨ extra p.2 gs t

end BitRace.Replay.Composite.ShapeTest

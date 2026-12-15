import tools.e3.ExtraRead

/-! 额外检查只在原程序已经进入深扫的三项输入上启用。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {g' : ℕ}

def enabled (c : Meter m) : Bool :=
  (ShapeTest.select c.1).isNone && (c.1.2.2 == tag 2) && decide (c.2.val=0)

theorem condition (m : ℕ) (gs : List ℕ) :
    enabled (meter m (raw gs)) = true ↔
    quick (raw gs) = none ∧ gs.length=2 ∧ m+1 ∣ (raw gs).size-1 := by
  have eq : tag gs.length = tag 2 ↔ gs.length=2 := by
    constructor
    · intro h
      have a : gs.length%Rad=2 := congrArg (fun v : Counter => v.1.val) h
      have hi : (tag gs.length).2=false := congrArg Prod.snd h
      have lt : gs.length < Rad := by
        by_contra! ge
        exact Bool.false_ne_true (hi.symm.trans (decide_eq_true ge))
      rwa [Nat.mod_eq_of_lt lt] at a
    · rintro h;rw [h]
  rw [enabled,(meter_eq m _).1,(meter_eq m _).2,quick,summary_raw]
  simp [eq,and_assoc,Nat.dvd_iff_mod_eq_zero]

theorem sound_equal (hm : 0 < m) (cop : (m+1).Coprime 6)
    (use : enabled (meter m (raw [g,g])) = true) : ¬(raw [g,g]).Prime := by
  have d := ((condition m _).mp use).2.2
  rw [size_two,show g+g+3-1=2*(g+1) by omega] at d
  have c2 : (m+1).Coprime 2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop
  have c3 : (m+1).Coprime 3 := Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cop
  have dv := c2.dvd_of_dvd_mul_left d
  intro hp
  have e : raw [g,g] = rep (g+1) 3 := rep_eq g 2
  rw [e] at hp
  obtain ⟨_,a,h⟩ := necessary (by omega) (by decide : 1 < 3) hp
  rw [h] at dv
  have eq := (c3.pow_right a).gcd_eq_one
  rw [Nat.gcd_eq_left dv] at eq
  omega

def castLeft : Cmd S → Cmd (S ⊕ S)
  | .halt v => .halt v
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v q => .putA v (.inl q)
  | .putB v q => .putB v (.inl q)
  | .getA j => .getA (fun v => .inl (j v))
  | .getB j => .getB (fun v => .inl (j v))

def splitTable (A B : S → Cmd S) : S ⊕ S → Cmd (S ⊕ S)
  | .inl s => castLeft (A s)
  | .inr s => lift (B s)

theorem left_runs (A B : S → Cmd S) (s : S) (r : Runs A s u a v tree) :
    Runs (splitTable A B) (.inl s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [splitTable,h];rfl)
  | read h _ ih => exact .read (by rw [splitTable,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [splitTable,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [splitTable,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [splitTable,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [splitTable,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [splitTable,h];rfl) ih


theorem right_runs (A B : S → Cmd S) (s : S) (r : Runs B s u a v tree) :
    Runs (splitTable A B) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [splitTable,h];rfl)
  | read h _ ih => exact .read (by rw [splitTable,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [splitTable,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [splitTable,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [splitTable,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [splitTable,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [splitTable,h];rfl) ih



end BitRace.Replay.Composite.ShapeTest

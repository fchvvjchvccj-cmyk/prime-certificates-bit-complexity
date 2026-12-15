import RaceDuoCounts

/-! 任一个雅可比符号为零时提前拒绝。这里只改变检查次序，保留逐字结果。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}

def lower (n a : ℕ) := (Prefix.symbol n ((a+n-2)%n) : ZMod n)
def upper (n a : ℕ) := (Prefix.symbol n ((a+2)%n) : ZMod n)

def gate (n a : ℕ) : Bool :=
  if 0 < a ∧ a < n then
    let u := lower n a
    if u = 0 then false
    else
      let v := upper n a
      if v = 0 then false else decide (u*v ≠ 1)
  else false

def attempt (n a : ℕ) := gate n a && Duo.check n a

theorem constant {K : Type} [Field K] (y : K) (hy : y^2=1) (j : ℕ) :
    Duo.right (y+y) j = 2 := by
  apply (Duo.trace_iff (show y*y=1 by rwa [← sq]) _).mpr
  rw [pow_mul,hy,one_pow]

theorem nonzero (h : Duo.check n a = true) : Duo.sign n a ≠ 0 := by
  have hp := Duo.sound h
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨lo,_,_,_,_,_,unit⟩ := (Duo.check_iff hp.pos).mp h
  rw [Duo.sign_eq lo]
  intro hz
  have eq : (a:ZMod n)^2=2^2 := by
    have := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    rw [this];norm_num
  let e := Duo.height n.size
  have gt : 0 < Duo.side e := by unfold Duo.side;positivity
  have u := (Duo.packet_iff _ _).mp unit 0 gt 0 gt
  have same : ∀ j, Duo.right (a:ZMod n) j = 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with ha|ha
    · rw [ha,show (2:ZMod n)=1+1 by ring]
      intro j
      simpa only [one_add_one_eq_two] using constant (1:ZMod n) (by simp) j
    · intro j
      rw [ha,show -(2:ZMod n)=(-1)+(-1) by ring]
      simpa using constant (-1:ZMod n) (by norm_num) j
  rw [same,same,sub_self] at u
  exact not_isUnit_zero u

theorem preserves (n a : ℕ) : attempt n a = Duo.check n a := by
  by_cases h : Duo.check n a = true
  · have hp := Duo.sound h
    have old := (Bool.and_eq_true _ _).mp ((Duo.attempt_eq n a).trans h)
    have g := old.1
    simp only [Duo.openWord,dite_eq_left hp.pos,decide_eq_true_eq] at g
    have nz : lower n a * upper n a ≠ 0 := nonzero h
    have ne : lower n a * upper n a ≠ 1 := g.2.2
    have l := left_ne_zero_of_mul nz
    have r := right_ne_zero_of_mul nz
    simp only [attempt,gate,ite_eq_left (And.intro g.1 g.2.1),ite_eq_right l,ite_eq_right r,
      decide_eq_true ne,Bool.true_and]
  · simp only [attempt,Bool.eq_false_iff.mpr h,Bool.and_false]

end BitRace.Replay.Composite.DuoStop

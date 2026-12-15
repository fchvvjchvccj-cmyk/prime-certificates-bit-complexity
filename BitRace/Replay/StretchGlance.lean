import BitRace.Replay.StretchMill

/-! The last scan must recognize the unit without reading the
unbounded value of a pair. The first pair may have magnitude one;
the remaining digits must vanish. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

variable {K J : ℕ} {B : ℤ} {a : Duo}

theorem height_zero (a : Duo) : height a ≤ 0 ↔ a=zero := by
  constructor
  · intro h
    unfold height at h
    have hx : a.x=0 := abs_nonpos_iff.mp ((max_le_iff.mp h).1)
    have hy : a.y=0 := abs_nonpos_iff.mp ((max_le_iff.mp h).2)
    cases a;cases hx;cases hy;rfl
  · rintro rfl
    simp [height,zero]

theorem low_single (h : highPair B a=zero) : lowPair B a=a := by
  have hx := congrArg Duo.x h
  have hy := congrArg Duo.y h
  change up B a.x=0 at hx
  change up B a.y=0 at hy
  have sx := split_word B a.x
  have sy := split_word B a.y
  rw [hx,mul_zero,add_zero] at sx
  rw [hy,mul_zero,add_zero] at sy
  unfold lowPair
  rw [← sx,← sy]

theorem low_test (hb : 6≤B) (u : Bool) :
    height a ≤ (u.toNat:ℤ) ↔
    height (lowPair B a) ≤ (u.toNat:ℤ) ∧ height (highPair B a) ≤ 0 := by
  rw [height_zero]
  constructor
  · intro h
    have t : highPair B a=zero := by
      unfold height at h
      have hu : (u.toNat:ℤ)≤1 := by cases u <;> decide
      have x := shift_zeros (show 0<B by omega) a.x (by omega)
      have y := shift_zeros (show 0<B by omega) a.y (by omega)
      simp only [highPair,x,y,zero]
    exact ⟨by rw [low_single t];exact h,t⟩
  · rintro ⟨x,y⟩
    rw [low_single y] at x
    exact x

abbrev Glance (K : ℕ) := Note K × Option (Pair (2^K)) × Bool × Bool

def glance0 (K : ℕ) : Glance K := (pack K init,none,true,false)

def scanDigit (q : Glance K) (d : Duo) (k : Bool) : Glance K :=
  (record K q.1 d,some (q.2.1.getD (hold _ d)),
    q.2.2.1 && decide (height d ≤ (q.2.1.isNone.toNat:ℤ)),k)

def writeInfo (q : Glance K) : Info K :=
  (q.2.1.getD (hold _ zero),q.1.2.2)

def watch (q : Glance K) (p : ℕ) (d : Duo) := scanDigit q d (Wheel.bit p)

end BitRace.PowerClass.Stretch.Sparse.Descend

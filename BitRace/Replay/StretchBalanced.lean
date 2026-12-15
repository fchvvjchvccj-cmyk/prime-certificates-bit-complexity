import BitRace.Replay.StretchWitnessLine

/-! A balanced radix digit. No sign bit beyond the existing column
is needed. Bounds below apply to negative integers as well. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def bot (B x : ℤ) := (x+B/2)%B-B/2
def up (B x : ℤ) := (x+B/2)/B
def zero : Duo := ⟨0,0⟩
def lowPair (B : ℤ) (a : Duo) : Duo := ⟨bot B a.x,bot B a.y⟩
def highPair (B : ℤ) (a : Duo) : Duo := ⟨up B a.x,up B a.y⟩

variable {B x y : ℤ} {a : Duo}

theorem split_word (B x : ℤ) : x=bot B x+B*up B x := by
  unfold bot up
  have := Int.emod_add_mul_ediv (x+B/2) B
  omega

theorem digit_range (hb : 0<B) (x : ℤ) :
    -(B/2)≤bot B x ∧ bot B x≤B/2 := by
  have lo := Int.emod_nonneg (x+B/2) hb.ne'
  have hi := Int.emod_lt_of_pos (x+B/2) hb
  unfold bot
  omega

theorem abs_digit (hb : 4≤B) (x : ℤ) :
    3*|bot B x| ≤ 2*(B-1) := by
  have h := abs_le.mpr (digit_range (by omega : 0<B) x)
  omega

theorem agree_low (B : ℤ) (a : Duo) : reveals B a (lowPair B a) := by
  exact ⟨⟨up B a.x, by change a.x-bot B a.x=B*up B a.x; linarith [split_word B a.x]⟩,
    ⟨up B a.y, by change a.y-bot B a.y=B*up B a.y; linarith [split_word B a.y]⟩⟩

theorem shift_zeros (hb : 0<B) (x : ℤ) (hx : |x|<B/3) : up B x=0 := by
  have p := abs_lt.mp hx
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)


theorem drop_bound (hb : 4≤B) {r : ℤ} (hx : 3*|x|<B*r+2) :
    3*|up B x| < r+2 := by
  have h : |B*up B x|≤|x| + |bot B x| := by
    rw [show B*up B x=x-bot B x by linarith [split_word B x]]
    exact abs_sub _ _
  rw [abs_mul,abs_of_pos (by omega : 0<B)] at h
  apply lt_of_mul_lt_mul_left _ (by omega : 0≤B)
  linarith [abs_digit hb x]

theorem lift_digit (B : ℤ) (x : ℤ) :
    B ∣ x-bot B x := ⟨up B x,by linarith [split_word B x]⟩

theorem low_zero (h : 0<B) {x : ℤ} (hx : B∣x) : bot B x=0 := by
  obtain ⟨k,rfl⟩ := hx
  unfold bot
  rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega),
    sub_self]

theorem low_congr {x y : ℤ} (h : B ∣ x-y) : bot B x=bot B y := by
  obtain ⟨k,hk⟩ := h
  have e : x+B/2=y+B/2+B*k := by omega
  rw [bot,e,Int.add_mul_emod_self_left]
  rfl

end BitRace.PowerClass.Stretch.Sparse.Descend

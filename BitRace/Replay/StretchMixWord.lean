import BitRace.Replay.StretchClip

/-! Applying a fixed two-by-two signed matrix to a column. A one-word
carry suffices. The divisibility by B is used only to discard the
first (zero) digit, not to guess any higher bits. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def total (m : Map2) (c x : Duo) : Duo :=
  ⟨c.x+dot m.top x,c.y+dot m.bot x⟩

variable {B : ℤ} {m : Map2} {r a b c : Duo}

theorem drop_add (hb : 0<B) (x y : ℤ) : up B (x+B*y)=up B x+y := by
  rw [up,show x+B*y+B/2=x+B/2+B*y by ring,Int.add_mul_ediv_left _ _ hb.ne']
  rfl

theorem row_exact (B e : ℤ) (r a : Duo) :
    e+dot r a=e+dot r (lowPair B a)+B*dot r (highPair B a) := by
  unfold dot lowPair highPair
  dsimp
  linear_combination r.x*(split_word B a.x)+r.y*(split_word B a.y)

theorem live_low (m : Map2) (c a : Duo) (B : ℤ) :
    lowPair B (total m c a)=lowPair B (total m c (lowPair B a)) := by
  have h (e : ℤ) (r : Duo) : bot B (e+dot r a)=bot B (e+dot r (lowPair B a)) := by
    apply low_congr
    exact ⟨dot r (highPair B a),by linear_combination row_exact B e r a⟩
  exact congrArg₂ Duo.mk (h c.x m.top) (h c.y m.bot)

theorem live_up (hb : 0<B) (m : Map2) (c a : Duo) :
    highPair B (total m c a) =
      total m (highPair B (total m c (lowPair B a))) (highPair B a) := by
  have h (e : ℤ) (r : Duo) : up B (e+dot r a)=
      up B (e+dot r (lowPair B a))+dot r (highPair B a) := by
    rw [row_exact B e r a,drop_add hb]
  exact congrArg₂ Duo.mk (h c.x m.top) (h c.y m.bot)


theorem product_bound (hb : 4≤B) (hr : weight r ≤ B) (a : Duo) :
    2*|dot r (lowPair B a)| ≤ B*B := by
  have lo : 0<B := by omega
  have bound (x y : ℤ) : 2*|x*bot B y| ≤ |x| * B := by
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by
      have := abs_le.mpr (digit_range lo y)
      omega) (abs_nonneg _)
  change 2*|r.x*bot B a.x+r.y*bot B a.y| ≤ B*B
  have q := mul_le_mul_of_nonneg_right hr lo.le
  unfold weight at q
  linarith [abs_add_le (r.x*bot B a.x) (r.y*bot B a.y),
    bound r.x a.x,bound r.y a.y]

theorem step_bound (hb : 4≤B) (hm : bounded m B) (hc : height c≤B) (a : Duo) :
    height (highPair B (total m c (lowPair B a))) ≤ B := by
  have pos : 0<B := by omega
  have term (x : ℤ) (r : Duo) (hx : |x|≤B) (hs : weight r≤B) :
      |up B (x+dot r (lowPair B a))|≤B := by
    let y := x+dot r (lowPair B a)
    have h : |B*up B y| ≤ |y| + |bot B y| := by
      rw [show B*up B y=y-bot B y by linarith [split_word B y]]
      exact abs_sub _ _
    rw [abs_mul,abs_of_pos pos] at h
    have e : 2*|y|≤2*B+B*B := by
      unfold y
      linarith [product_bound hb hs a,abs_add_le x (dot r (lowPair B a))]
    have q := abs_le.mpr (digit_range pos y)
    have t : 2*|bot B y| ≤ B := by omega
    change |up B y|≤B
    apply le_of_mul_le_mul_left _ pos
    nlinarith
  obtain ⟨p,q⟩ := max_le_iff.mp hc
  exact max_le (term _ _ p hm.1) (term _ _ q hm.2)

theorem zero_digit (hb : 0<B) (b : Duo) : lowPair B (scaled B b)=zero := by
  exact congrArg₂ Duo.mk (low_zero hb (dvd_mul_right B b.x)) (low_zero hb (dvd_mul_right B b.y))

theorem raise (hb : 0<B) (b : Duo) : highPair B (scaled B b)=b := by
  have e (q : ℤ) : up B (B*q)=q := by
    have h := drop_add hb 0 q
    have z : up B 0=0 := by unfold up;exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simpa only [zero_add,z] using h
  exact congrArg₂ Duo.mk (e b.x) (e b.y)

end BitRace.PowerClass.Stretch.Sparse.Descend

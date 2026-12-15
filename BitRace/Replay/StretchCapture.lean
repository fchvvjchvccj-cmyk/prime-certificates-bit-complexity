import BitRace.Replay.StretchBalanced

/-! Keep a three-column rolling prefix. The fourth incoming column
completes the snapshot precisely when it is nonzero in either lane.
The scale u and the full absolute height R are ghost data only. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def append (r : ℤ) (a d : Duo) : Duo := ⟨a.x+r*d.x,a.y+r*d.y⟩
def normed (r : ℤ) (a : Duo) := 3*height a ≤ 2*(r-1)
def trailed (u : ℤ) (a p : Duo) :=
  3*|a.x-u*p.x|≤2*(u-1) ∧ 3*|a.y-u*p.y|≤2*(u-1)

variable {u B r p e w : ℤ} {a s d : Duo}

theorem normed_low (hb : 4≤B) (t : Duo) : normed B (lowPair B t) := by
  unfold normed height lowPair
  dsimp
  rcases le_total |bot B t.x| |bot B t.y| with h|h
  · rw [max_eq_right h];exact abs_digit hb _
  · rw [max_eq_left h];exact abs_digit hb _

theorem normed_iff : normed r a ↔ 3*|a.x|≤2*(r-1) ∧ 3*|a.y|≤2*(r-1) := by
  unfold normed height
  omega

theorem normed_more (hr : 0<r) (ha : normed r a) (hd : normed B d) :
    normed (B*r) (append r a d) := by
  have term (x y : ℤ) (hx : 3*|x|≤2*(r-1)) (hy : 3*|y|≤2*(B-1)) :
      3*|x+r*y| ≤ 2*(B*r-1) := by
    have h := abs_add_le x (r*y)
    rw [abs_mul,abs_of_pos hr] at h
    linarith [mul_le_mul_of_nonneg_left hy hr.le]
  rw [normed_iff] at ha hd ⊢
  exact ⟨term _ _ ha.1 hd.1,term _ _ ha.2 hd.2⟩

theorem trail_more (ht : trailed u a s) (d : Duo) (hr : r=u*w) :
    trailed u (append r a d) (append w s d) := by
  subst r
  simpa only [trailed,append,mul_add,mul_assoc,add_sub_add_right_eq_sub] using ht


theorem trail_up (hu : 0<u) (hb : 4≤B) (ht : trailed u a s) :
    trailed (u*B) a (highPair B s) := by
  have term (x y : ℤ) (h : 3*|x-u*y| ≤ 2*(u-1)) :
      3*|x-u*B*up B y| ≤ 2*(u*B-1) := by
    have e : x-u*B*up B y=(x-u*y)+u*bot B y := by
      linear_combination u*(split_word B y)
    rw [e]
    have q := abs_add_le (x-u*y) (u*bot B y)
    rw [abs_mul,abs_of_pos hu] at q
    linarith [mul_le_mul_of_nonneg_left (abs_digit hb y) hu.le]
  exact ⟨term _ _ ht.1,term _ _ ht.2⟩

theorem size_window (hu : 0<u) (ht : trailed u a s)
    (ha : normed r a) (hr : r=u*w) : height s≤w := by
  have term (x y : ℤ) (h : 3*|x-u*y| ≤ 2*(u-1)) (g : 3*|x| ≤ 2*(r-1)) :
      |y| ≤ w := by
    have e : |u*y|≤|x| + |x-u*y| := by
      simpa only [sub_sub_cancel] using (abs_sub x (x-u*y))
    rw [abs_mul,abs_of_pos hu] at e
    by_contra! bad
    have t : u*(w+1) ≤ u*|y| := mul_le_mul_of_nonneg_left (by omega) hu.le
    linarith [abs_nonneg x]
  rw [normed_iff] at ha
  exact max_le (term _ _ ht.1 ha.1) (term _ _ ht.2 ha.2)

theorem nonzero_column (hr : 0<r) (ha : normed r a) (hd : d≠zero) :
    r ≤ 3*height (append r a d) := by
  have term {x y : ℤ} (h : y≠0) (g : 3*|x|≤2*(r-1)) :
      r ≤ 3*|x+r*y| := by
    have q : |r*y| ≤ |x+r*y| + |x| := by
      simpa only [add_sub_cancel_left] using abs_sub (x+r*y) x
    have t : 1≤|y| := by have := abs_pos.mpr h;omega
    rw [abs_mul,abs_of_pos hr] at q
    linarith [le_mul_of_one_le_right hr.le t]
  rw [normed_iff] at ha
  by_cases h : d.x=0
  · have y : d.y≠0 := by
      intro t
      apply hd
      cases d;cases h;cases t;rfl
    exact (term y ha.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by decide))
  · exact (term h ha.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by decide))

def good (K : ℕ) (a h : Duo) := ∃ u e : ℤ, 0<u ∧ 0≤e ∧
  gap a (scaled u h) e ∧ 16*e*3^K ≤ height a

theorem sharp {K : ℕ} (hk : 8≤K) : 48*(3:ℤ)^K ≤ ((2:ℤ)^K)^3 := by
  rw [← pow_mul,mul_comm K 3,pow_mul]
  induction K, hk using Nat.le_induction with
  | base => decide
  | succ K _ ih =>
    rw [pow_succ,← mul_assoc,pow_succ (2^3)]
    exact mul_le_mul ih (by decide) (by decide) (by positivity)

theorem precise {K : ℕ} (hk : 8≤K) (hu : 0<u)
    (big : u=1 ∨ u*((2:ℤ)^K)^3 ≤ 3*height a)
    (ht : trailed u a s) : good K a s := by
  refine ⟨u,u-1,hu,by omega,?_,?_⟩
  · exact ⟨by change |a.x-u*s.x|≤u-1;have := ht.1;omega,
      by change |a.y-u*s.y|≤u-1;have := ht.2;omega⟩
  · rcases big with h|h
    · rw [h];simp [height]
    · have eq := mul_le_mul_of_nonneg_left (sharp hk) hu.le
      linarith [show (0:ℤ)≤3^K by positivity]

end BitRace.PowerClass.Stretch.Sparse.Descend

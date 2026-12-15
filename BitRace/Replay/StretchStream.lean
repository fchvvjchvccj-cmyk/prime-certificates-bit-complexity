import BitRace.Replay.StretchRolling

/-! Read both ends in one low-to-high scan, no count of the
significant columns in the finite state. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

variable {K J : ℕ} {a x : Duo} {m : Snapshot} {B r : ℤ}

def digits (B : ℤ) : ℕ → Duo → List Duo
  | 0, _ => []
  | j+1, z => lowPair B z :: digits B j (highPair B z)

def padded (B : ℤ) (J : ℕ) (a : Duo) := 3*height a < B^J+2

theorem drop (h : 4≤B) (size : padded B (J+1) a) : padded B J (highPair B a) := by
  unfold padded height at *
  rw [pow_succ'] at size
  have hx := drop_bound h (show 3*|a.x|< B*B^J+2 by omega)
  have hy := drop_bound h (show 3*|a.y|< B*B^J+2 by omega)
  simp only [highPair]
  omega

theorem no_room (size : padded B 0 a) : a=zero := by
  unfold padded height at size
  rw [pow_zero] at size
  have hx : |a.x|=0 := by have := abs_nonneg a.x;omega
  have hy : |a.y|=0 := by have := abs_nonneg a.y;omega
  have x := abs_eq_zero.mp hx
  have y := abs_eq_zero.mp hy
  cases a;cases x;cases y;rfl

theorem radix (r B : ℤ) (p a : Duo) :
    append (B*r) (append r p (lowPair B a)) (highPair B a) = append r p a := by
  simp only [append,lowPair,highPair,Duo.mk.injEq]
  constructor
  · linear_combination -r*(split_word B a.x)
  · linear_combination -r*(split_word B a.y)


theorem readout (hk : 8≤K) (h : View K r x m) (sz : padded (2^K) J a) :
    View K ((2^K)^J*r) (append r x a)
      ((digits (2^K) J a).foldl (addDigit (2^K)) m) := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  induction J generalizing m x r a with
  | zero =>
    have hz := no_room sz
    have e : append r x a=x := by rw [hz];simp [append,zero]
    rw [e,pow_zero,one_mul]
    exact h
  | succ j ih =>
    rw [digits,List.foldl_cons,pow_succ,mul_assoc]
    have hq := ih (clicked hk h (normed_low hb a)) (drop hb sz)
    rw [radix] at hq
    exact hq

def seen (K J : ℕ) (a : Duo) :=
  ((digits (2^K) J a).foldl (addDigit (2^K)) init).best

theorem signalOK (hk : 8≤K) (sz : padded (2^K) J a) :
    good K a (seen K J a) := by
  have q := readout hk (empty K) sz
  have e : append 1 zero a=a := by simp [append,zero]
  rw [e] at q
  exact q.top

def matrix (K J : ℕ) (a : Duo) : Map2 :=
  plan (lowPair (2^K) a) (seen K J a) K

def jump (K J : ℕ) (a : Duo) := divide (2^K) (app (matrix K J a) a)

theorem jump_good (hk : 8≤K) (sz : padded (2^K) J a) (ho : odd a) :
    Stage a (lowPair (2^K) a) (seen K J a) (jump K J a) K := by
  obtain ⟨u,e,hu,he,hg,ht⟩ := signalOK hk sz
  obtain ⟨b,hb⟩ := stages hu he ho (agree_low (2^K) a) hg ht le_rfl
  have t : jump K J a=b := by
    unfold jump matrix
    rw [hb.value]
    simp only [divide,scaled,Int.mul_ediv_cancel_left _ (show (2:ℤ)^K≠0 by positivity)]
  rw [t]
  exact hb

end BitRace.PowerClass.Stretch.Sparse.Descend

import BitRace.Replay.PowerRange

/-! If the final modulus suffices for either global test, and the
orbit contains all e-th powers with small e, scanning each term
even for a single step cannot meet either race. -/
namespace BitRace.PowerClass.Lower
open Sign
variable {n h e a b : ℕ}

theorem centred {N D E : ℤ} {B : ℕ} (fm : Centred.Form n N h D E B) : n < h^4 := by
  let v : ℤ := h
  have lower : 8 ≤ v := fm.lower
  have pos : 1 ≤ (B:ℤ) := by have := fm.pos;omega
  have more : 8*(B:ℤ)^3 ≤ v := fm.extra
  have low : (B:ℤ) ≤ v := by
    have u := le_self_pow₀ pos (by decide : (3:ℕ) ≠ 0)
    omega
  have hi : 8* |E| < v^2 :=
    lt_of_lt_of_le fm.cap (by rw [pow_two];exact mul_le_mul_of_nonneg_left low (by omega))
  have a : |N| ≤ 1 + v* |D| + v^2* |E| := by
    rw [fm.expand]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
    simp [v,abs_mul]
  have c : 2* |D| ≤ v := fm.balance
  have u : 2*v* |D| ≤ v^2 := by nlinarith
  have z : 8*v^2* |E| ≤ v^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hi.le (sq_nonneg v)]
  have vb : 8^2 ≤ v^2 := pow_le_pow_left₀ (by decide) lower 2
  have y : |N| < v^4 := by nlinarith [mul_le_mul_of_nonneg_left vb (sq_nonneg v)]
  rw [fm.sign] at y
  unfold v at y
  exact_mod_cast y

theorem end_large (pos : 1 < h) (job : End n h) : n.size ≤ 4*h.size := by
  have strong : n < h^4 := by
    rcases job with ⟨lt,_⟩|⟨_,_,_,_,fm,_⟩
    · exact lt.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
    exact centred fm
  have v := strong.trans (Nat.pow_lt_pow_left (Nat.lt_size_self h) (by decide : (4:ℕ)≠0))
  rw [← pow_mul,mul_comm] at v
  exact Nat.size_le.mpr v

theorem growth (ha : 72 ≤ a) : 24*a^2 ≤ 2^(a/2) := by
  have step (k : ℕ) (start : 36 ≤ k) : 216*k^2 ≤ 2^k := by
    induction k,start using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2:ℕ)]
      nlinarith
  have v := Nat.pow_le_pow_left (show a ≤ 3*(a/2) by omega) 2
  exact le_trans (by nlinarith) (step (a/2) (by omega))

theorem large_count (hb : 131072 ≤ b) (lo : 4*b.size ≤ a)
    (m : h.size ≤ (a+1)*b) :
    6*a*(2*b^2+h.size) ≤ 2^a := by
  have bs : 18 ≤ b.size := Nat.lt_size.mpr hb
  have ha : 72 ≤ a := by omega
  have v : b^2 ≤ 2^(a/2) := by
    have small := Nat.pow_le_pow_left (Nat.lt_size_self b).le 2
    rw [← pow_mul] at small
    exact small.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have times := Nat.mul_le_mul (growth ha) v
  rw [← pow_add] at times
  refine le_trans ?_ (times.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have d : 2*b^2+h.size ≤ 4*a*b^2 := by
    have j : 2*b^2 ≤ 2*a*b^2 := by nlinarith [Nat.mul_le_mul_right (b^2) (show 2≤2*a by omega)]
    have t : h.size ≤ 2*a*b^2 := m.trans (Nat.mul_le_mul (by omega)
      (Nat.le_self_pow (by decide) b))
    nlinarith
  exact (Nat.mul_le_mul_left (6*a) d).trans_eq (by ring)

theorem expensive (ok : Covers n h e) (pos : 0 < e) (width : n.size ≤ 4*h.size)
    (hb : 131072 ≤ n.size) (tiny : 20*n.size.size*e ≤ n.size) :
    2*n.size^2 < period n h := by
  let z := (h.size-1)/e
  have bs := (Focus.Sample.logarithm hb).1
  have lo : 4*n.size.size ≤ z := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have x : 4*n.size.size*e+1 ≤ h.size := by nlinarith
    omega
  have m : h.size ≤ (z+1)*n.size := by
    have d := Nat.mod_add_div (h.size-1) e
    have r := Nat.mod_lt (h.size-1) pos
    have a : h.size ≤ (z+1)*e := by
      unfold z
      rw [add_mul,mul_comm _ e,one_mul]
      omega
    exact a.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have fit : z*e < h.size := by
    have hi := Nat.div_mul_le_self (h.size-1) e
    have live : 0 < h.size := Nat.lt_size.mpr (by have := ok.1;omega)
    unfold z
    omega
  have many := count ok pos (by omega : 32 ≤ z) fit
  by_contra! no
  have le := Nat.mul_le_mul_left (6*z) (Nat.add_le_add_right no h.size)
  exact many.not_ge (le.trans (large_count hb lo m))

end BitRace.PowerClass.Lower

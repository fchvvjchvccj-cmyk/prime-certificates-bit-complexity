import CubicMass

/-! 用有理数幂和整数长度证明有限位采样的并集界。 -/
namespace BitRace.Triad

theorem wordMargin {b D : ℕ} (sq : D^2≤2^b) :
    b*D ≤ 2^((b+1)/2 + Nat.clog 2 b) := by
  have dl : D ≤ 2^((b+1)/2) := by
    have h : D^2 ≤ (2^((b+1)/2))^2 := by
      rw [← pow_mul]
      exact sq.trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_contra! bad
    exact (not_lt_of_ge h) (Nat.pow_lt_pow_left bad (by decide : 2≠0))
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul dl (Nat.le_pow_clog (by decide) _)

theorem wordCount {b d M h w : ℕ} (db : d*b≤M)
    (bound : 55*h≤19*d) (count : w≤(M/d+1)*h) :
    55*b*w ≤ 19*(b+1)*M := by
  calc
    _ ≤ 55*b*((M/d+1)*h) := Nat.mul_le_mul_left _ count
    _ = b*(M/d+1)*(55*h) := by ring
    _ ≤ b*(M/d+1)*(19*d) := Nat.mul_le_mul_left _ bound
    _ = 19*(b*(M/d*d)+d*b) := by ring
    _ ≤ 19*(b*M+M) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) db)
    _ = _ := by ring

theorem oneWord {b w M : ℕ} (hb : 64 ≤ b) (hm : 0 < M)
    (h : 55*b*w ≤ 19*(b+1)*M) :
    (w:ℚ)/M ≤ 247/704 := by
  have hp : 0 < (M:ℚ) := by positivity
  rw [div_le_iff₀ hp]
  have g : 704*w≤247*M := by
    by_contra! bad
    have a := Nat.mul_lt_mul_of_pos_left bad (show 0<b by omega)
    have l := Nat.mul_le_mul_right M hb
    nlinarith
  have r : 704*(w:ℚ)≤247*M := by exact_mod_cast g
  linarith

theorem risk {b k : ℕ} {D : ℚ} (sq : D^2≤2^b) (steps : b+12≤3*k) :
    D*(247/704:ℚ)^k < 1/64 := by
  have p : 0 < k := by omega
  have h : (247/704:ℚ)^(2*k) * 2^(3*k) < 1 := by
    rw [pow_mul,pow_mul (2:ℚ),← mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) p.ne'
  have t : D^2*4096 ≤ 2^(3*k) := by
    calc
      _ ≤ (2:ℚ)^b * 2^12 := by norm_num; linarith
      _ = (2:ℚ)^(b+12) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) steps
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left t
    (by positivity : 0 ≤ (247/704:ℚ)^(2*k))) h
  rw [mul_comm 2 k,pow_mul] at ht
  nlinarith

end BitRace.Triad

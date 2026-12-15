import BitRace.Replay.TripleRate
/-! 同一字长的三个参数范围。阶门槛计入未分解余因子的位数。 -/
namespace BitRace.ShortOrder.Triples

private theorem log_bound (b N m s : ℕ) (large : N ≤ b) (room : 2*N ≤ 2^s)
    (small : m*s ≤ N) (one : 1 ≤ s) (start : 1 ≤ N) : m*b.size ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases first : b < 2*N
    · have lim : b.size ≤ s := Nat.size_le.mpr (first.trans_le room)
      exact (Nat.mul_le_mul_left m lim).trans (small.trans large)
    have half := ih (b/2) (by omega) (by omega)
    have step := EF.Criterion.Binary.half_size (e := b) (by omega)
    have le := (Nat.le_mul_of_pos_right m one).trans small
    rw [step,mul_add,mul_one]
    omega

theorem room2048 {b : ℕ} (hb : 2048 ≤ b) : Room b (b/32) 10 447 := by
  have := log_bound b 2048 170 12 hb (by decide) (by decide) (by decide) (by decide)
  unfold Room top
  omega

theorem room4096 {b : ℕ} (hb : 4096 ≤ b) : Room b (b/10) 10 447 := by
  have := log_bound b 4096 315 13 hb (by decide) (by decide) (by decide) (by decide)
  unfold Room top
  omega

theorem room131072 {b : ℕ} (hb : 131072 ≤ b) : Room b (b/4) 13 8532 := by
  have := log_bound b 131072 7200 18 hb (by decide) (by decide) (by decide) (by decide)
  unfold Room top
  omega

def loose (b : ℕ) := if 131072 ≤ b then b/4 else if 4096 ≤ b then b/10 else b/32

theorem loose_ge (b : ℕ) : b / 32 ≤ loose b := by
  unfold loose
  split_ifs <;> omega

theorem loose_rate {p : ℕ} (hp : p.Prime) (hb : 2048 ≤ p.size)
    {c : ZMod p} (hc : c ≠ 0) {D : Finset Bits}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤ 2^top p.size (loose p.size)) :
    2*p.size*D.card < 2^WordScan.width p.size := by
  have lo : p-1 ≤ 2^p.size := (Nat.sub_le _ _).trans (Nat.lt_size_self p).le
  have d10 : (p-1).divisors.card^10 ≤ 2^(447+p.size) := by
    rw [pow_add]
    exact (tau_tenth _).trans (Nat.mul_le_mul_left _ lo)
  have d13 : (p-1).divisors.card^13 ≤ 2^(8532+p.size) := by
    rw [pow_add]
    exact (tau_thirteen _).trans (Nat.mul_le_mul_left _ lo)
  unfold loose at bad
  split at bad
  next high => exact scaled_words hp hb hc d13 (room131072 high) len bad
  split at bad
  next mid => exact scaled_words hp hb hc d10 (room4096 mid) len bad
  next => exact scaled_words hp hb hc d10 (room2048 hb) len bad

end BitRace.ShortOrder.Triples

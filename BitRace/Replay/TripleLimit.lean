import BitRace.Replay.TripleRate

/-! 用粗略常数给出任意固定指数的约数界，指数先于位长确定。 -/
namespace BitRace.ShortOrder

open Finset

def loss (s : ℕ) := s*s*2^s

private def allowance (s p : ℕ) := if p < 2^s then s*s else 0

private theorem sum_allowance (n s : ℕ) :
    ∑ p ∈ n.primeFactors, allowance s p ≤ loss s := by
  rw [show (∑ p ∈ n.primeFactors, allowance s p) =
      ∑ p ∈ n.primeFactors.filter (· < 2^s), allowance s p by
        symm
        apply sum_subset (filter_subset _ _)
        intro p hp hn
        exact ite_eq_right fun lt => hn (mem_filter.mpr ⟨hp,lt⟩)]
  have sub : n.primeFactors.filter (· < 2^s) ⊆ range (2^s) :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  apply le_trans (b := ∑ _p ∈ range (2^s), s*s)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun p _ => by unfold allowance; split <;> omega
  · simp [loss, mul_comm]

private theorem exp_any {s p : ℕ} (hs : 0 < s) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^s ≤ 2 ^ allowance s p * p^e := by
  unfold allowance
  split
  next =>
    have base : e+1 ≤ 2^s * 2^(e/s) := by
      have he : e < (e/s+1)*s :=
        (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
      rw [mul_comm] at he
      exact Nat.le_trans he (Nat.mul_le_mul (show s ≤ 2^s from Nat.lt_two_pow_self.le) (show e/s+1 ≤ 2^(e/s) from Nat.lt_two_pow_self))
    calc
      _ ≤ (2^s * 2^(e/s))^s := Nat.pow_le_pow_left base _
      _ = 2^(s*s) * 2^(e/s*s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
        (Nat.div_mul_le_self e s)).trans (Nat.pow_le_pow_left hp _))
  next h =>
    rw [pow_zero, one_mul]
    calc
      _ ≤ (2^e)^s := Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) s
      _ = (2^s)^e := pow_right_comm _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) e

theorem tau_power (n : ℕ) {s : ℕ} (hs : 0 < s) :
    n.divisors.card ^ s ≤ 2 ^ loss s * n := by
  by_cases hn : n = 0
  · simp [hn, hs.ne']
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ allowance s p * p^(n.factorization p) :=
      Finset.prod_le_prod fun p hp => exp_any hs (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = 2^(∑ p ∈ n.primeFactors, allowance s p) * n := by
      rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (sum_allowance n s))

namespace Triples

/-- 固定分母的显式进入门槛，机器无须计算这个量。 -/
def start (r : ℕ) := 2048+(13*(6*r))^2+45*(6*r)+3*loss (6*r)

def residual (b r : ℕ) := b/2 - b/r

private theorem small_log {b : ℕ} (hb : 128 ≤ b) : b.size^2 ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases little : b < 256
    · have h : b.size ≤ 8 := Nat.size_le.mpr little
      exact (Nat.pow_le_pow_left h 2).trans (by omega)
    have step := EF.Criterion.Binary.half_size (e := b) (by omega)
    have h := ih (b/2) (by omega) (by omega)
    have lo : 3 ≤ (b/2).size := Nat.lt_size.mpr (by omega : 2^2 ≤ b/2)
    rw [step]
    nlinarith [show 2*(b/2) ≤ b by omega]

theorem room_any {b r : ℕ} (hr : 2 ≤ r) (hb : start r ≤ b) :
    Room b (residual b r) (6*r) (loss (6*r)) := by
  let k := 6*r
  have l : 2048+(13*k)^2+45*k+3*loss k ≤ b := hb
  have h : 13*k*b.size ≤ b := by
    have h₁ : (13*k)^2 ≤ b := by omega
    have h₂ := small_log (b := b) (by omega)
    by_contra! too
    have hi := Nat.pow_lt_pow_left too (by decide : 2 ≠ 0)
    rw [mul_pow] at hi
    exact hi.not_ge ((Nat.mul_le_mul h₁ h₂).trans_eq (sq b).symm)
  have div : b/r ≤ b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left (b/r) hr).trans (Nat.div_mul_le_self _ _))
  have eq : top b (residual b r)+b/r = b := by unfold top residual;omega
  have rem := Nat.mod_add_div b r
  have lt := Nat.mod_lt b (by omega : 0 < r)
  have q : 6*b < k*(b/r)+k := by unfold k;nlinarith
  change k*(44+13*b.size+top b (residual b r))+3*(loss k+b) < k*b
  have coef := congrArg (fun x => k*x) eq
  nlinarith only [coef,h,q,l,Nat.zero_le b,Nat.zero_le ((13*k)^2)]

theorem near_full {p r : ℕ} (hr : 2 ≤ r) (hp : p.Prime) (hb : start r ≤ p.size)
    {c : ZMod p} (hc : c ≠ 0) {D : Finset Bits}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤
      2^top p.size (residual p.size r)) :
    2*p.size*D.card < 2^WordScan.width p.size := by
  refine scaled_words hp (by unfold start at hb;omega) hc ?_ (room_any hr hb) len bad
  rw [pow_add]
  exact (tau_power _ (by omega : 0 < 6*r)).trans
    (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.lt_size_self p).le))

end Triples
end BitRace.ShortOrder

import tools.e3.DuoMarked

/-! 计数 Prefix.binary 所做的非终止转移。每次转移后最大操作数至少保留原来的一半。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}
open BitRace.PlusTrace.Prefix

def steps : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | i+1, a, b =>
    if b=1 then 0 else
    if a=0 then 0 else
    if a%2=0 then steps i (a/2) b + 1 else
    if b ≤ a then steps i (a-b) b + 1 else steps i (b-a) a + 1

theorem fuel (i a b : ℕ) : steps i a b ≤ i := by
  induction i generalizing a b with
  | zero => simp [steps]
  | succ i ih =>
    rw [steps]
    split_ifs <;> first | omega | exact Nat.succ_le_succ (ih _ _)

private theorem link {s t j : ℕ} (h : max s t ≤ 2^j*s.gcd t)
    (sz : max a b ≤ 2*max s t) (dv : s.gcd t ∣ a.gcd b) (pos : 0 < b) :
    max a b ≤ 2^(j+1)*a.gcd b := by
  rw [pow_succ',mul_assoc]
  exact sz.trans (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) dv))))

theorem progress (hb : b%2=1) (hi : Prefix.weight a b < i) (zero : Prefix.binary i a b=0) :
    max a b ≤ 2^(steps i a b)*a.gcd b := by
  induction i generalizing a b with
  | zero => omega
  | succ i ih =>
    rw [Prefix.binary] at zero
    rw [steps]
    by_cases h₁ : b=1
    · simp [h₁] at zero
    rw [ite_eq_right h₁] at zero ⊢
    by_cases h₀ : a=0
    · simp [h₀]
    rw [ite_eq_right h₀] at zero ⊢
    by_cases he : a%2=0
    · rw [ite_eq_left he] at zero ⊢
      have hz : Prefix.binary i (a/2) b=0 := by
        dsimp only at zero
        split at zero <;> omega
      have ht : Prefix.weight (a/2) b < i := by
        have := EF.Criterion.Binary.half_size (by omega : 0<a)
        unfold Prefix.weight at *
        omega
      apply link (ih hb ht hz) (by omega) _ (by omega)
      exact Nat.dvd_gcd (by
        have e : a/2*2=a := by omega
        exact (Nat.gcd_dvd_left _ _).trans ((dvd_mul_right (a/2) 2).trans (dvd_of_eq e))) (Nat.gcd_dvd_right _ _)
    rw [ite_eq_right he] at zero ⊢
    by_cases h : b ≤ a
    · rw [ite_eq_left h] at zero ⊢
      have ht : Prefix.weight (a-b) b < i := by
        have := Nat.size_le_size (Nat.sub_le a b)
        unfold Prefix.weight at *
        omega
      apply link (ih hb ht zero) (by omega) _ (by omega)
      exact Nat.dvd_gcd ((Nat.dvd_sub_iff_left h (Nat.gcd_dvd_right _ _)).mp
        (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    rw [ite_eq_right h] at zero ⊢
    have hz : Prefix.binary i (b-a) a=0 := by
      dsimp only at zero
      split at zero <;> omega
    have ht : Prefix.weight (b-a) a < i := by
      have := Nat.size_le_size (Nat.sub_le b a)
      unfold Prefix.weight at *
      omega
    apply link (ih (by omega) ht hz) (by omega) _ (by omega)
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.dvd_sub_iff_left (by omega : a ≤ b)
      (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))

def count (n X : ℕ) := steps (4*n.size+2) (minus n X) n

theorem many {X : ℕ} (ho : Odd n) (h : Narrow n X) (hz : Prefix.symbol n (minus n X)=0) :
    7*n.size ≤ 16*count n X+8 := by
  have pos := ho.pos
  have lt : minus n X < n := Nat.mod_lt _ pos
  have room : Prefix.weight (minus n X) n < 4*n.size+2 := by
    have := Nat.size_le_size lt.le
    unfold Prefix.weight
    omega
  have lo : n ≤ 2^(count n X)*(minus n X).gcd n :=
    (le_max_right _ _).trans (progress (Nat.odd_iff.mp ho) room hz)
  have he : n^2 ≤ 2^(count n X*2+n.size/8)*n := by
    apply (Nat.pow_le_pow_left lo 2).trans
    rw [mul_pow,← pow_mul,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ h
  rw [sq] at he
  have ub := Nat.le_of_mul_le_mul_right he pos
  have := Nat.size_le.mpr (ub.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
    (Nat.lt_succ_self _)))
  omega

end BitRace.Replay.Composite.DuoStop

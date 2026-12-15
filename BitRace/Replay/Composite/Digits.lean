import BitRace.Replay.Composite.Structure

namespace BitRace.Replay.Composite.Digits

variable {B F a r d u j s p K N b : ℕ}

/-- 商的一位由所有候选的借位决定，候选数只依赖固定基数。 -/
def quotient (B F r d : ℕ) :=
  Nat.findGreatest (fun i => i*F ≤ B*r+d) (B-1)

theorem quotient_step (hb : 0 < B) (hr : r < F) (hd : d < B) :
    let i := quotient B F r d
    i < B ∧ B*r+d = i*F+(B*r+d-i*F) ∧ B*r+d-i*F < F := by
  let P := fun i => i*F ≤ B*r+d
  let i := Nat.findGreatest P (B-1)
  have hl : P i := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P])
  have h : i ≤ B-1 := Nat.findGreatest_le _
  have hu : ¬ P (i+1) := by
    by_cases ht : i+1 ≤ B-1
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) ht
    · unfold P
      rw [show i+1 = B by omega]
      nlinarith
  unfold P at hl hu
  rw [add_mul, one_mul] at hu
  change i < B ∧ B*r+d = i*F+(B*r+d-i*F) ∧ B*r+d-i*F < F
  omega

/-- 已有前缀值为 a²+r。读两位 d 后，试减 i(2Ba+i)。 -/
def rootDigit (B a r d : ℕ) :=
  Nat.findGreatest (fun i => i*(2*B*a+i) ≤ B^2*r+d) (B-1)

theorem root_step (hb : 0 < B) (hr : r < 2*a+1) (hd : d < B^2) :
    let i := rootDigit B a r d
    let t := B^2*r+d-i*(2*B*a+i)
    i < B ∧ (a^2+r)*B^2+d = (B*a+i)^2+t ∧ t < 2*(B*a+i)+1 := by
  let P := fun i => i*(2*B*a+i) ≤ B^2*r+d
  let i := Nat.findGreatest P (B-1)
  have hl : P i := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P])
  have h : i ≤ B-1 := Nat.findGreatest_le _
  have hu : ¬ P (i+1) := by
    by_cases ht : i+1 ≤ B-1
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) ht
    · unfold P
      rw [show i+1 = B by omega]
      nlinarith [Nat.mul_le_mul_left (B^2) (show r ≤ 2*a by omega)]
  unfold P at hl hu
  let t := B^2*r+d-i*(2*B*a+i)
  have he : t+i*(2*B*a+i) = B^2*r+d := Nat.sub_add_cancel hl
  change i < B ∧ (a^2+r)*B^2+d = (B*a+i)^2+t ∧ t < 2*(B*a+i)+1
  exact ⟨by omega,by nlinarith only [he],by nlinarith only [he,hu]⟩

theorem root_final (hr : r < 2*a+1) : (a^2+r).sqrt = a := by
  have hl : a ≤ (a^2+r).sqrt := Nat.le_sqrt.mpr (by nlinarith)
  have hu : (a^2+r).sqrt < a+1 := Nat.sqrt_lt.mpr (by nlinarith)
  omega

/-- 显式符号位、零余数和奇偶位构成确定性检查，毋需猜测平方根。 -/
def test (F u j : ℕ) : Bool :=
  let p := (u-1)/F
  let s := (u-1)%F+1+F*j
  let t := 4*(p-j)
  let d := (s^2-t).sqrt
  decide (j < p ∧ t ≤ s^2 ∧ d^2 = s^2-t ∧ d%2 = s%2)

theorem test_iff : test F u j = true ↔ Hit F u j := by
  simp only [test,decide_eq_true_eq,Hit,Roots]
  constructor
  · rintro ⟨h,hl,he,hm⟩
    exact ⟨h,by omega,_,by omega,hm⟩
  · rintro ⟨h,_,d,hd,hm⟩
    refine ⟨h,by omega,?_⟩
    rw [show ((u-1)%F+1+F*j)^2-4*((u-1)/F-j) = d*d by rw [← sq]; omega,
      Nat.sqrt_eq,← sq]
    exact ⟨rfl,hm⟩

/-- 仅为扫描方案的条件预算。此处没有假设已有对应的 Runs 证明。 -/
def allowance (K N : ℕ) := (20*N+24)*(20*K*N+1)

theorem small_share (hk : 100000 ≤ K) (hn : 1 ≤ N) (hw : K*N ≤ 3*b) :
    12*allowance K N ≤ b^2 := by
  have h₁ : 20*N+24 ≤ 44*N := by omega
  have h₂ : 20*K*N+1 ≤ 21*K*N := by nlinarith
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ := Nat.pow_le_pow_left hw 2
  have h₅ := Nat.mul_le_mul_right (K*N^2) hk
  unfold allowance
  nlinarith only [h₃,h₄,h₅,Nat.zero_le (K*N^2)]

end BitRace.Replay.Composite.Digits

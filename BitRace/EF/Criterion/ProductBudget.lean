import BitRace.EF.Criterion.Binary
import BitRace.EF.Criterion.Guarded
import Conjectures.PrimeCertificates.FasterUniformBitRace.CMPath

/-! 特定成本口径的两条界。装载公式按输入、证书、标志、列和栈间反转分计，
    超支结论要求每次模乘确实串行调用相应扫描核。 -/

namespace BitRace.EF.Criterion.MulDigit

variable {K n b q u c t : ℕ}

def loading (K b n : ℕ) := 1 + (b + 1) + (2*K*n + 1) + (4*K+2)*n +
  1 + ((4*K+2)*n + 1) + (4*K+2)*n

def loaded (K b : ℕ) := loading K b (columns K b) + steps K (columns K b)

theorem loaded_eq (K b : ℕ) :
    loaded K b = (16*K+8) * (columns K b)^2 + (14*K+10) * columns K b + b + 6 := by
  unfold loaded loading
  rw [exact_steps]
  ring

theorem loaded_concrete (hb : 2048 ≤ b) :
    3 * (loaded 32 b + 64*b) ≤ 2*b^2 ∧ loaded 32 b + 64*b < CM.V b := by
  have hs := (columns_bounds (K := 32) (by decide) (show 0 < b by omega)).2.2
  have ht := Nat.pow_le_pow_left hs.le 2
  have h : 3 * (loaded 32 b + 64*b) ≤ 2*b^2 := by
    rw [loaded_eq]
    nlinarith only [ht, hb, hs, Nat.mul_le_mul_right b hb]
  exact ⟨h, Nat.lt_of_mul_lt_mul_left (h.trans_lt (CM.two_sq_lt_three_V hb))⟩

/-- 任意固定块宽。即使扣掉每次调用的停机，N 轮也需要此下界。 -/
def scan (K b : ℕ) := steps K (columns K b) - 1

theorem scan_lower (hk : 0 < K) (hb : 0 < b) :
    16 * b^2 ≤ K * scan K b := by
  have h := Nat.pow_le_pow_left (columns_bounds hk hb).2.1 2
  rw [mul_pow] at h
  rw [scan,exact_steps,Nat.add_sub_cancel]
  nlinarith only [h,Nat.zero_le (K * columns K b ^ 2), Nat.zero_le (K * columns K b)]

theorem scan_over (hk : 0 < K) (hb : 65 ≤ b) (hc : K ≤ 16 * c)
    (ht : c * scan K b ≤ t) : CM.V b < CM.U b ∧ CM.U b < t := by
  have h := scan_lower hk (by omega : 0 < b)
  have h₁ : b ^ 2 ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ ≤ 16 * c * b^2 := Nat.mul_le_mul_right _ hc
      _ = c * (16 * b^2) := by ring
      _ ≤ c * (K * scan K b) := Nat.mul_le_mul_left _ h
      _ = K * (c * scan K b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have h₂ : b * (b-1) ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact ⟨CM.V_lt_U hb, (CM.U_lt_mul_pred hb).trans_le (h₂.trans h₁)⟩

theorem two_powers (hn : 1 < n) (hu : n = q*u+1)
    (hk : 0 < K) (hb : 65 ≤ n.size) (hc : K + 48 ≤ 16 * n.size)
    (ht : (Binary.calls u + Binary.calls q) * scan K n.size ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t :=
  scan_over hk hb (by have := (Binary.chain hn hu).1; omega) ht

/-- 逐字判据首个费马幂自己就足以超支。后续的因子表和剥除尚未计入。 -/
theorem first_power (hn : 1 < n)
    (hk : 0 < K) (hb : 65 ≤ n.size) (hc : K + 32 ≤ 16 * n.size)
    (ht : Binary.calls (n-1) * scan K n.size ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t := by
  have := Binary.pred_size hn
  have := (Binary.spec 1 0 (n-1)).2.1
  exact scan_over hk hb (by omega) ht

end BitRace.EF.Criterion.MulDigit

import BitRace.Replay.FixedFloor

/-! 保持现有抽样和五次模乘不变。把装载、前筛、复位各项直接合并，
    对全部输入长度用同一个块宽 K 给出更紧的共同前缀上界。 -/

namespace BitRace.Dispatch

open Marked.MontGuard Replay EF.Criterion EF.Criterion.Mont
variable {K b : ℕ}

theorem compressed (K b : ℕ) :
    fixed K b =
    (5*limbs b K+(WordScan.width b+4)/K+7)*Sweep.cost (wide K) (limbs b K) +
    (13*b+4*WordScan.width b+24+3*(5*K+2)*limbs b K) := by
  simp only [fixed,BitRace.Frame.prefixFee,BitRace.Frame.feedCost,BitRace.Frame.turnCost,
    total,stepCost,wide]
  ring

theorem upper (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    K*fixed K b ≤ 159*b^2 := by
  let N := limbs b K
  let S := (WordScan.width b+4)/K
  let A := 5*N+S+7
  let C := Sweep.cost (wide K) N
  let E := 13*b+4*WordScan.width b+24+3*(5*K+2)*N
  have len : K*N ≤ b+K+1 := Nat.mul_div_le _ _
  have num : K*S ≤ WordScan.width b+4 := Nat.mul_div_le _ _
  have lo := Nat.mul_le_mul_right N hk
  have wi : 8*WordScan.width b ≤ 8+3*b := by unfold WordScan.width;omega
  have ha : 8*(K*A) ≤ 55*b+80 := by
    rw [show 8*(K*A)=40*(K*N)+8*(K*S)+56*K by unfold A;ring]
    omega
  have ce : C = 20*(K*N)+8*N+4 := by unfold C Sweep.cost wide;ring
  have c : 100*C ≤ 2251*b := by omega
  have rest : E ≤ 32*b := by
    rw [show E=13*b+4*WordScan.width b+24+15*(K*N)+6*N by unfold E;ring]
    omega
  have joint : 2251*(K*A)+3200*K ≤ 15900*b := by omega
  rw [compressed]
  change K*(A*C+E) ≤ _
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<100)
  calc
    _ = K*A*(100*C)+100*K*E := by ring
    _ ≤ K*A*(2251*b)+100*K*(32*b) := Nat.add_le_add (Nat.mul_le_mul_left _ c)
      (Nat.mul_le_mul_left _ rest)
    _ = (2251*(K*A)+3200*K)*b := by ring
    _ ≤ 15900*b*b := Nat.mul_le_mul_right _ joint
    _ = _ := by ring

theorem tight (hk : 16384 ≤ K) (hb : 8*K ≤ b) : 103*fixed K b ≤ b^2 := by
  have := upper hk hb
  have := Nat.mul_le_mul_right (fixed K b) hk
  omega

end BitRace.Dispatch

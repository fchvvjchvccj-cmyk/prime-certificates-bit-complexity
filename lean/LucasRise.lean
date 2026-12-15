import LucasWatch
import BitRace.Replay.SignedBoot
import BitRace.Replay.MontGuard

/-! 固定标记的解释、真实 rise 的提前退出语义和逐次计时。 -/

namespace BitRace.EF.Criterion.LucasWatch

open BitRace.ShortOrder.Prefix.Shift BitRace.Marked

variable {n K x v : ℕ}

theorem marked (ho : Odd n) (K x : ℕ) :
    let R := (2^K)^MontGuard.limbs n.size K
    x ≡ R * MontGuard.decode n R x [MOD n] := by
  dsimp only
  rw [mul_comm]
  exact MontGuard.represented (n := n) (by obtain ⟨d,hd⟩ := ho; omega)
    (((Nat.coprime_two_left.mpr ho).pow_left _).pow_left _)

theorem sameColumns (K n : ℕ) : columns K n = MontGuard.limbs n.size K := rfl

/-- 与 E3 的 CarryTrap.squares 使用相同递归，不要求依赖协作者未提交的模块。 -/
def count (a : ZMod n) : ℕ → ℕ
  | 0 => 0
  | j+1 => if a = -1 then 0 else if j = 0 ∨ a = 1 then 0 else count (a*a) j + 1

theorem signs (n v : ℕ) :
    (flags n v true = true ↔ (v : ZMod n) = -1) ∧
    (flags n v false = true ↔ (v : ZMod n) = 1) := by
  simp only [flags,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  constructor
  · exact add_eq_zero_iff_eq_neg
  · trivial

private theorem raised (n v : ℕ) :
    ((v^2 : ℕ) : ZMod n) = (v : ZMod n)*v := by rw [Nat.cast_pow,sq]

private theorem tail (n v j : ℕ) :
    count ((v^2 : ℕ) : ZMod n) (j+1) + 1 = used n v j ∧
    (rise ((v^2 : ℕ) : ZMod n) (j+1)).map Nat.succ =
      if flags n (v^(2^used n v j)) true then some (used n v j) else none := by
  induction j generalizing v with
  | zero =>
    simp [count,rise,used,(signs n (v^2)).1]
  | succ j ih =>
    rw [count,rise,used]
    by_cases hm : ((v^2 : ℕ) : ZMod n) = -1
    · have hf := (signs n (v^2)).1.mpr hm
      simp [hm,done,hf]
    have hf := Bool.eq_false_iff.mpr (mt (signs n (v^2)).1.mp hm)
    by_cases hp : ((v^2 : ℕ) : ZMod n) = 1
    · have hu := (signs n (v^2)).2.mpr hp
      rw [ite_eq_right hm,ite_eq_right hm]
      simp [hp,done,hf,hu]
    have hu := Bool.eq_false_iff.mpr (mt (signs n (v^2)).2.mp hp)
    obtain ⟨hc,hr⟩ := ih (v^2)
    rw [raised] at hc hr
    simp only [hm,hp,ite_false,Nat.succ_ne_zero,false_or,done,hf,hu,Bool.false_or,
      Bool.false_eq_true]
    rw [hc,pow_add,pow_one,pow_mul,hr]
    split <;> simp [Nat.add_comm]

/-- 起点不是正负一、至少还可平方一次时，used 等于 rise 实际所用的平方数。
    出口的负根标志和步数恢复数学结果，程序要输出步数仍需另计。 -/
theorem rise_iff (hm : (v : ZMod n) ≠ -1) (hp : (v : ZMod n) ≠ 1) (j : ℕ) :
    count (v : ZMod n) (j+2) = used n v j ∧
    rise (v : ZMod n) (j+2) =
      if flags n (v^(2^used n v j)) true then some (used n v j) else none := by
  have ht := tail n v j
  rw [raised] at ht
  rw [count,rise]
  simpa only [hm,hp,ite_false,Nat.succ_ne_zero,false_or] using ht

/-- 固定标记下已实际执行的平方可直接计入任何后继上界。 -/
theorem charged (K N j : ℕ) (hm : (v : ZMod n) ≠ -1) (hp : (v : ZMod n) ≠ 1) :
    count (v : ZMod n) (j+2) * LucasSweep.bill K N ≤ LucasSweep.total K N (used n v j) ∧
    count (v : ZMod n) (j+2) * LucasSweep.bill K N ≤
      used n v j * LucasSweep.bill K N + (j+1) := by
  rw [(rise_iff hm hp j).1]
  exact floor_paid K N _ j

end BitRace.EF.Criterion.LucasWatch

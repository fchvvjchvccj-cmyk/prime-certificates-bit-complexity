import BitRace.EF.Criterion.Product

/-! 把乘积子程序的轨迹接到冻结指令，并给出具体长度界和任意固定倍数的余量。 -/

namespace BitRace.EF.Criterion.MulDigit

open Sweep BitRace.Machines

/-- 从已排好列的栈帧进入，跨所有列数和所有操作数共用一个程序和同一地址。
    保留外部栈底以及已写出的位。 -/
theorem compiled (K : ℕ) (e : Lane K ≃ Column (width K)) :
    ∃ (k : ℕ) (P : Code k) (pc : Fin (k + 1)), ∀ (n : ℕ), 0 < n →
      ∀ (x y z : ℕ) (u a b o : Bits) (s : ℕ),
        BitRace.loop P false s pc u [] (stack (rows e n x y z 0 1) a) b o =
          if steps K n ≤ s then
            some (decide (x * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n), o.reverse)
          else none := by
  obtain ⟨k, addr, _⟩ := addresses (State K)
  refine ⟨k, UniformPair.compile addr (machine e) (start K) false,
    addr (UniformPair.active (start K)), ?_⟩
  intro n hn x y z u a b o s
  simpa only [Nat.add_zero] using
    (check_modular e x y z u a b hn).simulation addr (start K) false o s

def columns (K b : ℕ) := (b + K - 1) / K

theorem columns_bounds {K b : ℕ} (hk : 0 < K) (hb : 0 < b) :
    0 < columns K b ∧ b ≤ K * columns K b ∧ K * columns K b < b + K := by
  have he := Nat.div_add_mod (b + K - 1) K
  have hr := Nat.mod_lt (b + K - 1) hk
  unfold columns
  refine ⟨?_, by omega, by omega⟩
  exact Nat.div_pos (by omega) hk

/-- 普通乘积用至少两倍的位数，不会发生模 2^(Kn) 截断后假相等。 -/
theorem full_product {K b : ℕ} (e : Lane K ≃ Column (width K)) (hk : 0 < K) (hb : 0 < b)
    {x y z : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (hz : z < 2 ^ (2 * b))
    (u a c : Bits) :
    let n := columns K (2 * b)
    Trace (machine e) (decide (x * y = z)) (start K)
      u (stack (rows e n x y z 0 1) a) c (steps K n) 0 := by
  obtain ⟨hn, h₁, _⟩ := columns_bounds hk (by omega : 0 < 2 * b)
  have hpow : 2 ^ (2 * b) ≤ (2 ^ K) ^ columns K (2 * b) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h₁
  have hxy : x * y < 2 ^ (2 * b) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact check_product e u a c hn (hxy.trans_le hpow) (hz.trans_le hpow)

/-- K=128 时，单个全乘积之外可以另付 100b 的线性费用。 -/
theorem concrete {b : ℕ} (hb : 2048 ≤ b) :
    3 * (steps 128 (columns 128 (2 * b)) + 100 * b) ≤ 2 * b ^ 2 := by
  let n := columns 128 (2 * b)
  have hn := (columns_bounds (K := 128) (by decide) (by omega : 0 < 2 * b)).2.2
  have hs : 64 * n ≤ b + 63 := by change 128 * n < _ at hn; omega
  have ht := Nat.pow_le_pow_left hs 2
  change 3 * (steps 128 n + 100 * b) ≤ _
  rw [exact_steps]
  nlinarith only [ht, hb, hs, Nat.mul_le_mul_right b hb]

theorem scaled {K n : ℕ} (hk : 0 < K) (hn : 0 < n) : steps K n ≤ 29 * K * n ^ 2 := by
  rw [exact_steps]
  have ht := Nat.le_mul_of_pos_left (n ^ 2) hk
  nlinarith only [ht, hn, Nat.le_self_pow (by decide : 2 ≠ 0) n]

/-- 固定 J 个、各占至多 D*b 位的独立乘积帧，对任意固定倍率 M 都能压低核心费用。
    不包括装载、转换与程序间的数据传递。 -/
theorem arbitrary (J D M : ℕ) (hd : 0 < D) :
    ∃ K, 0 < K ∧ ∀ b ≥ K, M * J * steps K (columns K (D * b)) ≤ b ^ 2 := by
  let K := 29 * M * J * (D + 1) ^ 2 + 1
  have hk : 0 < K := by unfold K; omega
  refine ⟨K, hk, ?_⟩
  intro b hb
  let n := columns K (D * b)
  obtain ⟨hn, _, hu⟩ := columns_bounds hk (show 0 < D * b from Nat.mul_pos hd (hk.trans_le hb))
  have h₁ : K * n ≤ (D + 1) * b := by
    rw [add_mul D 1 b, one_mul]
    exact hu.le.trans (Nat.add_le_add_left hb _)
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ ≤ K * (M * J * (29 * K * n ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scaled hk hn))
    _ = 29 * M * J * (K * n) ^ 2 := by ring
    _ ≤ 29 * M * J * ((D + 1) * b) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ ≤ K * b ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end BitRace.EF.Criterion.MulDigit

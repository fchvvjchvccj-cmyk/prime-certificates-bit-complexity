import BitRace.EF.Criterion.MulPass

/-! 任意固定块宽 K 的乘积核验在两栈上的精确轨迹。输入是已排好列的合法栈帧。
    控制状态的数量与乘数、列数无关。伪造的目标也走完同样多的指令。 -/

namespace BitRace.EF.Criterion.MulDigit

open Sweep BitRace.Machines

variable {K n i : ℕ}

/-- 第 i 轮开始时，标志位在 i，部分积为 x 的低 i 位乘 y，y 轨左移 i 位。 -/
def frame (e : Lane K ≃ Column (width K)) (n x y z i : ℕ) :=
  rows e n x ((2 ^ K) ^ i * y) z (x % (2 ^ K) ^ i * y) (2 ^ i)

theorem round_spec (e : Lane K ≃ Column (width K)) (x y z : ℕ) (hi : i < n) :
    let v := walk (rule e) (init K) (frame e n x y z i)
    v.2 = frame e n x y z (i+1) ∧
    (v.1.mark = true ↔ i + 1 = n) ∧
    (v.1.agree = true ↔ (x % (2 ^ K) ^ (i+1) * y) % (2 ^ K) ^ n = z % (2 ^ K) ^ n) := by
  have hr : Ready x ((2 ^ K) ^ i * y) (2 ^ i) (init K).factor.val (x / (2 ^ K) ^ i % 2 ^ K) K :=
    .inr ⟨i,rfl,dvd_mul_right _ _,rfl⟩
  obtain ⟨hv, hm, ha⟩ := pass e n hr (x % (2 ^ K) ^ i * y) z
  have he : x % (2 ^ K) ^ i * y + x / (2 ^ K) ^ i % 2 ^ K * ((2 ^ K) ^ i * y) =
      x % (2 ^ K) ^ (i + 1) * y := by rw [Nat.mod_pow_succ]; ring
  have h₁ : 2 ^ K * ((2 ^ K) ^ i * y) = (2 ^ K) ^ (i+1) * y := by rw [pow_succ', mul_assoc]
  have h₂ : 2 * 2 ^ i = 2 ^ (i+1) := (pow_succ' _ _).symm
  simp only [init, Fin.val_zero, Bool.toNat_false, zero_add, he, h₁, h₂, true_and] at hv hm ha
  refine ⟨hv, hm.trans ?_, ha⟩
  rcases (show i + 1 ≤ n from hi).eq_or_lt with ht | ht
  · rw [ht, Nat.div_self (by positivity)]
    exact iff_of_true rfl rfl
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) ht)]
    omega

abbrev State (K : ℕ) := PC (Control K) (width K)

def endRound (q : Control K) : UniformPair.Cmd (State K) :=
  if q.mark then .stop q.agree else .putB false (.check false (init K))

def machine (e : Lane K ≃ Column (width K)) : State K → UniformPair.Cmd (State K) :=
  program (rule e) endRound

def start (K : ℕ) : State K := .enter false (init K)

theorem same_instruction {S : Type} {f : S → UniformPair.Cmd S} {s r : S}
    {v : Bool} {x a b : Bits} {t z : ℕ} (he : f s = f r)
    (h : Trace f v r x a b t z) : Trace f v s x a b t z := by
  cases h with
  | stop h => exact .stop (he.trans h)
  | read h hr => exact .read (he.trans h) hr
  | putA h hr => exact .putA (he.trans h) hr
  | getA h hr => exact .getA (he.trans h) hr
  | putB h hr => exact .putB (he.trans h) hr
  | getB h hr => exact .getB (he.trans h) hr
  | skip h hr => exact .skip (he.trans h) hr

/-- 任意一轮开始直到停止，包含恰好一次停机指令。 -/
theorem remaining (e : Lane K ≃ Column (width K)) (x y z : ℕ) (u a b : Bits)
    (hi : i < n) :
    Trace (machine e) (decide (x * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n)) (start K)
      u (stack (frame e n x y z i) a) b ((n - i) * cost (width K) n + 1) 0 := by
  induction h : n - i using Nat.strong_induction_on generalizing i with
  | ind r ih =>
    let data := frame e n x y z i
    let v := walk (rule e) (init K) data
    obtain ⟨hd, hm, hz⟩ := round_spec e x y z hi
    have hv : v.2 = frame e n x y z (i + 1) := hd
    let flag := decide (x * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n)
    have hr : Trace (machine e) flag (.done v.1) u (stack v.2 a) b
        ((n - (i + 1)) * cost (width K) n + 1) 0 := by
      by_cases he : i + 1 = n
      · have hm' : v.1.mark = true := hm.mpr he
        have hz' : v.1.agree = flag := by
          rw [he, Nat.mod_mul_mod] at hz
          exact Bool.eq_iff_iff.mpr (hz.trans (decide_eq_true_iff.symm))
        rw [he, Nat.sub_self, Nat.zero_mul]
        exact .stop (by simp only [machine, program, duplex, endRound, hm', ite_true, hz'])
      · have hm' : v.1.mark = false := Bool.eq_false_iff.mpr (fun ht => he (hm.mp ht))
        have hs := ih (n - (i + 1)) (by omega) (i := i + 1) (by omega) rfl
        rw [hv]
        exact same_instruction (by simp [machine, program, duplex, endRound, start, push, hm']) hs
    have hh := roundtrip (f := rule e) (exit := endRound) (q := init K) data hr
    have hlen : data.length = n := length_rows _ _ _ _ _ _ _
    rw [hlen, show (n - (i + 1)) * cost (width K) n + 1 + cost (width K) n =
        r * cost (width K) n + 1 by
      rw [show r = n - (i + 1) + 1 by omega, Nat.add_mul]
      omega] at hh
    exact hh

def steps (K n : ℕ) := n * cost (width K) n + 1

theorem check_modular (e : Lane K ≃ Column (width K)) (x y z : ℕ) (u a b : Bits)
    (hn : 0 < n) :
    Trace (machine e) (decide (x * y % (2 ^ K) ^ n = z % (2 ^ K) ^ n)) (start K)
      u (stack (rows e n x y z 0 1) a) b (steps K n) 0 := by
  simpa [frame, steps, Nat.mod_one] using remaining e x y z u a b hn

theorem check_product (e : Lane K ≃ Column (width K)) {x y z : ℕ} (u a b : Bits)
    (hn : 0 < n) (hxy : x * y < (2 ^ K) ^ n) (hz : z < (2 ^ K) ^ n) :
    Trace (machine e) (decide (x * y = z)) (start K)
      u (stack (rows e n x y z 0 1) a) b (steps K n) 0 := by
  have h := check_modular e x y z u a b hn
  rwa [Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hz] at h

theorem exact_steps (K n : ℕ) : steps K n = (16 * K + 8) * n ^ 2 + 4 * n + 1 := by
  unfold steps cost width
  ring

end BitRace.EF.Criterion.MulDigit

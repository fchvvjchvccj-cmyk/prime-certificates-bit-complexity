import BitRace.EF.Criterion.Roundtrip

/-!
把 x、左移中的 y、目标 z、部分积 t 和一个移动标志交错存放。
标志扫到第 i 列时才从该列取 x_i。此前的 y 列都是零，之后 x_i 留在有限控制里。
-/

namespace BitRace.EF.Criterion.MulDigit

open Sweep

abbrev Digit (K : ℕ) := Fin (2 ^ K)
abbrev Lane (K : ℕ) := Digit K × Digit K × Digit K × Digit K × Bool

def width (K : ℕ) := 4 * K + 1

/-- 每个固定的位编码都可用。机器输入仍然按原题的低位优先顺序接收。 -/
theorem codec_exists (K : ℕ) : Nonempty (Lane K ≃ Column (width K)) := by
  apply Fintype.card_eq.mp
  have he : Fintype.card (Column (width K)) = Fintype.card (Fin (width K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (width K))
  rw [he, Fintype.card_fun]
  simp only [Lane, Digit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    ← mul_assoc]
  rw [width, pow_succ, mul_comm 4 K, pow_mul]
  ring

structure Control (K : ℕ) where
  factor : Digit K
  carry : Digit K
  prev : Digit K
  mark : Bool
  agree : Bool
  deriving Fintype

def init (K : ℕ) : Control K := ⟨0,0,0,false,true⟩

variable {K : ℕ}

def digit (K a : ℕ) : Digit K := ⟨a % 2 ^ K, Nat.mod_lt _ (by positivity)⟩

def tick (q : Control K) (l : Lane K) : Control K × Lane K :=
  let (x,y,z,t,m) := l
  let a := if m then x else q.factor
  let h := q.carry.val + t.val + a.val * y.val
  let r := digit K h
  (⟨a, digit K (h / 2 ^ K), y, m, q.agree && decide (r = z)⟩,
    x, q.prev, z, r, q.mark)

def rule (e : Lane K ≃ Column (width K)) : Rule (Control K) (width K) :=
  fun q c => let y := tick q (e.symm c); (y.1, e y.2)

/-- 标志带用二进制单热点数编码，其余轨道的基数为 2^K。 -/
def lane (K x y z t m : ℕ) : Lane K :=
  (digit K x, digit K y, digit K z, digit K t, decide (m % 2 = 1))

def rows (e : Lane K ≃ Column (width K)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (Column (width K))
  | 0, _, _, _, _, _ => []
  | n + 1, x, y, z, t, m =>
    e (lane K x y z t m) :: rows e n (x / 2 ^ K) (y / 2 ^ K) (z / 2 ^ K) (t / 2 ^ K) (m / 2)

theorem length_rows (e : Lane K ≃ Column (width K)) (n x y z t m : ℕ) :
    (rows e n x y z t m).length = n := by
  induction n generalizing x y z t m with
  | zero => rfl
  | succ n ih => simp [rows, ih]

/-- 标志未到时，y 的相应低列全零。标志离开后寄存器已保存正确的本轮因子。 -/
def Ready (x y m f a : ℕ) (K : ℕ) : Prop :=
  (m = 0 ∧ f = a) ∨
    ∃ i, m = 2 ^ i ∧ (2 ^ K) ^ i ∣ y ∧ a = x / (2 ^ K) ^ i % 2 ^ K

variable {x y z t m f a : ℕ}

theorem advance (h : Ready x y m f a K) :
    let b := if m % 2 = 1 then x % 2 ^ K else f
    b * (y % 2 ^ K) = a * (y % 2 ^ K) ∧
      Ready (x / 2 ^ K) (y / 2 ^ K) (m / 2) b a K := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, rfl, hd, rfl⟩
  · exact ⟨rfl, .inl ⟨rfl,rfl⟩⟩
  cases i with
  | zero =>
    simp only [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by decide : 1 < 2), ite_true]
    exact ⟨trivial, .inl ⟨rfl,rfl⟩⟩
  | succ i =>
    rw [pow_succ' 2, pow_succ' (2 ^ K)] at *
    have hp : 0 < 2 ^ K := by positivity
    have hy : y % 2 ^ K = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right _ _) hd)
    refine ⟨by simp [hy], .inr ⟨i, Nat.mul_div_cancel_left _ (by decide), ?_, ?_⟩⟩
    · obtain ⟨w, rfl⟩ := hd
      rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
      exact dvd_mul_right _ _
    · rw [Nat.div_div_eq_div_mul]

theorem carry_fits (c a : Digit K) (t y : ℕ) :
    c.val + t % 2 ^ K + a.val * (y % 2 ^ K) < 2 ^ K * 2 ^ K := by
  have hp : 0 < 2 ^ K := by positivity
  have h₁ := Nat.mod_lt y hp
  have h₂ := Nat.mod_lt t hp
  have h₃ := Nat.mul_le_mul (show a.val ≤ 2 ^ K - 1 from Nat.le_pred_of_lt a.isLt)
    (Nat.le_pred_of_lt h₁)
  rw [Nat.pred_eq_sub_one] at h₃
  have h₄ : 2 ^ K = 2 ^ K - 1 + 1 := by omega
  nlinarith only [h₃, h₄, h₂, c.isLt, congrArg (fun j => j ^ 2) h₄]

theorem digit_and_tail (B n a z : ℕ) :
    a % B = z % B ∧ a / B % B ^ n = z / B % B ^ n ↔ a % B ^ (n+1) = z % B ^ (n+1) := by
  rw [pow_succ']
  constructor
  · rintro ⟨ha,hb⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := z), ha, hb]
  · intro h
    have h₁ := congrArg (· % B) h
    have h₂ := congrArg (· / B) h
    simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h₁
    simp only [Nat.mod_mul_right_div_self] at h₂
    exact ⟨h₁,h₂⟩

end BitRace.EF.Criterion.MulDigit

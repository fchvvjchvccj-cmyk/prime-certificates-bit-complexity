import BitRace.EF.Criterion.Collision

/-! 在任意预先给出的底数表和短码表中，同时排除三个方向的廉价中间值。 -/

namespace BitRace.EF.Criterion

open Finset

/-- 同时考察反复平方和从高位开始处理 p−1 时互不相交的两段。 -/
inductive Side where
  | square
  | high
  | low
  deriving DecidableEq

/-- 对平方序列不另给索引。高段给出前缀，低段给出剩余的后缀。 -/
def extra (s : Side) (i : ℕ) : ℕ := if s = .square then 0 else i

def key (s : Side) (b p i : ℕ) : ℕ :=
  match s with
  | .square => 0
  | .high => (p - 1) / 2 ^ (b - i)
  | .low => (p - 1) % 2 ^ i

def exponent (s : Side) (b p i : ℕ) : ℕ :=
  match s with
  | .square => 2 ^ i
  | .high => (p - 1) / 2 ^ (b - i)
  | .low => (p - 1) / 2 ^ i

/-- 只在 b = 128m、2m ≤ i < 62m 时使用。 -/
def width (m : ℕ) (s : Side) (i : ℕ) : ℕ := 124 * m - i - extra s i

/-- 表可依赖位数、方向、底数、轮号及公开的索引，不再免费提供整个 p。
    除了宽度以内的二进制串外，甚至允许另有 m 位状态或辅助信息。 -/
structure Book (m : ℕ) where
  short : Side → ℕ → ℕ → ℕ → Finset (ℕ × ℕ)
  few : ∀ s a i k, (short s a i k).card ≤ 2 ^ (width m s i + m)
  small : ∀ s a i k, ∀ r ∈ short s a i k,
    r.1 < 2 ^ (2 * (128 * m)) ∧ 0 < r.2 ∧ r.2 < 2 ^ (2 * (128 * m))

variable {m : ℕ}

private def hit (s : Side) (a i k : ℕ) (r : ℕ × ℕ) : Finset ℕ :=
  collision (decide (s = .low)) a (2 ^ i) (if s = .square then 2 ^ i else k) r

private def badAt (B : Book m) (s : Side) (a i : ℕ) : Finset ℕ :=
  (range (2 ^ extra s i)).biUnion fun k =>
    (B.short s a i k).biUnion (hit s a i k)

private theorem badAt_card (B : Book m) (s : Side) {a i : ℕ} (ha : a < 2 ^ (128 * m))
    (hi : i < 62 * m) : (badAt B s a i).card ≤ 6 * (128 * m) * 2 ^ (125 * m) := by
  let h := 6 * (128 * m) * 2 ^ i
  have h₁ (k : ℕ) (hk : k ∈ range (2 ^ extra s i)) :
      ((B.short s a i k).biUnion (hit s a i k)).card ≤ 2 ^ (width m s i + m) * h := by
    have hk' : (if s = Side.square then 2 ^ i else k) ≤ 2 ^ i := by
      split
      · exact le_rfl
      · next hs => simpa [extra, hs] using (mem_range.mp hk).le
    refine (card_biUnion_le_card_mul _ _ h fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (B.few s a i k))
    obtain ⟨hx, _, hy⟩ := B.small s a i k r hr
    exact collision_card _ ha (by positivity) hk' hx hy
  refine (card_biUnion_le_card_mul _ _ _ h₁).trans ?_
  rw [card_range]
  have he : extra s i + (width m s i + m) + i = 125 * m := by
    unfold width extra
    split <;> omega
  unfold h
  calc
    _ = 6 * (128 * m) * (2 ^ extra s i * 2 ^ (width m s i + m) * 2 ^ i) := by ring
    _ ≤ _ := by rw [← pow_add, ← pow_add, he]

/-- 同一个完全确定的坏集供三类叶和两台机器使用。 -/
private def badSteps (B : Book m) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => (range (60 * m)).biUnion fun j =>
    let i := 2 * m + j
    badAt B .square a i ∪ badAt B .high a i ∪ badAt B .low a i

private def badOrder (m : ℕ) : Finset ℕ :=
  (range (2 ^ (127 * m))).image fun t => 2 ^ m * t + 1

def exceptions (B : Book m) (A : Finset ℕ) : Finset ℕ :=
  badSteps B A ∪ badOrder m

theorem exceptions_card (B : Book m) {A : Finset ℕ} (hA : A.card ≤ 2 ^ m)
    (ha : ∀ a ∈ A, a < 2 ^ (128 * m)) :
    (exceptions B A).card ≤ 3 * (60 * m) * (6 * (128 * m)) * 2 ^ (126 * m) + 2 ^ (127 * m) := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · let h := 6 * (128 * m) * 2 ^ (125 * m)
    refine (card_biUnion_le_card_mul _ _ (60 * m * (3 * h)) ?_).trans ?_
    · intro a ha'
      refine (card_biUnion_le_card_mul _ _ (3 * h) ?_).trans (by rw [card_range])
      intro j hj
      have hi : 2 * m + j < 62 * m := by have := mem_range.mp hj; omega
      have hw (s : Side) : (badAt B s a (2 * m + j)).card ≤ h := badAt_card B s (ha a ha') hi
      refine (card_union_le _ _).trans ?_
      have h₁ := card_union_le (badAt B .square a (2 * m + j)) (badAt B .high a (2 * m + j))
      have := hw .square
      have := hw .high
      have := hw .low
      omega
    · refine (Nat.mul_le_mul_right _ hA).trans ?_
      unfold h
      rw [show 126 * m = m + 125 * m by omega, pow_add]
      exact le_of_eq (by ring)
  · exact card_image_le.trans (card_range _).le

/-- 把全部多项式系数吸收到一段空余位。 -/
theorem ample {m : ℕ} (hm : 64 ≤ m) : 2 ^ 28 * m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h₁ : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      nlinarith [Nat.mul_le_mul_right (m ^ 2) hm]
    rw [pow_succ (2 : ℕ) m]
    nlinarith only [ih, h₁]

theorem ample_linear {m : ℕ} (hm : 64 ≤ m) : 2 * (128 * m) < 2 ^ (2 * m - 1) := by
  have h := ample hm
  have h₁ : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
  exact lt_of_lt_of_le (show 2 * (128 * m) < 2 ^ m by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem outside {m : ℕ} (hm : 64 ≤ m) (B : Book m)
    {A : Finset ℕ} (hA : A.card ≤ 2 ^ m) (ha : ∀ a ∈ A, a < 2 ^ (128 * m)) :
    ∃ p ∈ primesAt (128 * m), p ∉ exceptions B A := by
  have h₁ : 6 * (128 * m) * (3 * (60 * m) * (6 * (128 * m)) + 1) ≤ 2 ^ m := by
    have h := ample hm
    have h₂ : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
    nlinarith only [h, h₂, Nat.zero_le m]
  have h₂ := exceptions_card B hA ha
  have h₃ : (exceptions B A).card ≤
      (3 * (60 * m) * (6 * (128 * m)) + 1) * 2 ^ (127 * m) := by
    rw [add_mul, one_mul]
    exact h₂.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) le_rfl)
  apply exists_mem_notMem_of_card_lt_card
  apply Nat.lt_of_mul_lt_mul_left
  refine lt_of_le_of_lt ?_ (primesAt_many (b := 128 * m) (by omega))
  refine (Nat.mul_le_mul_left _ h₃).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h₁).trans (by rw [← pow_add, show m + 127 * m = 128 * m by omega])

/-- 理论上可供后端编码的充分多样性要求。 -/
def Hard (m p : ℕ) (B : Book m) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 2 ≤ a → a < p → ∀ i, 2 * m ≤ i → i < 62 * m → ∀ s,
    ∀ r ∈ B.short s a i (key s (128 * m) p i), ¬ Represents p a (exponent s (128 * m) p i) r

private theorem no_large_two_part {p : ℕ} (hp : p.Prime) (hs : p.size = 128 * m)
    (ho : p ∉ badOrder m) : ¬2 ^ m ∣ p - 1 := by
  intro hd
  have hu := Nat.size_le.mp hs.le
  have hv : (p - 1) / 2 ^ m < 2 ^ (127 * m) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 127 * m + m = 128 * m by omega]
    omega
  apply ho
  refine mem_image.mpr ⟨_, mem_range.mpr hv, ?_⟩
  rw [Nat.mul_div_cancel' hd]
  have : 0 < p := hp.pos
  omega

theorem outside_hard {B : Book m} {A : Finset ℕ} {p : ℕ} (hm : 64 ≤ m)
    (hp : p ∈ primesAt (128 * m)) (ho : p ∉ exceptions B A) : Hard m p B A := by
  obtain ⟨hpp, hs⟩ := mem_primesAt.mp hp
  have hu := Nat.size_le.mp hs.le
  have hl : 2 ^ (128 * m - 1) < p := by
    apply lt_of_le_of_ne (Nat.lt_size.mp (by omega))
    intro h
    rw [← h] at hpp
    have := hpp.eq_one_of_pow
    omega
  have hn := no_large_two_part hpp hs (fun h => ho (mem_union_right _ h))
  intro a ha ha₂ hap i hi hi' s r hr he
  obtain ⟨hx, hy, _⟩ := B.small s a i _ r hr
  have h₁ : 2 * (128 * m) ≤ 2 ^ (i - 1) :=
    (ample_linear hm).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : key s (128 * m) p i < 2 ^ extra s i := by
    cases s with
    | square => simp [key, extra]
    | high =>
      simp only [key, extra, ite_eq_right (by decide : Side.high ≠ .square)]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
        show i + (128 * m - i) = 128 * m by omega]
      omega
    | low => simpa [key, extra] using Nat.mod_lt (p - 1) (show 0 < 2 ^ i by positivity)
  have hh : p ∈ hit s a i (key s (128 * m) p i) r := by
    cases s with
    | square =>
      exact forward_hit (D := 2 ^ i) hpp ha₂
        (h₁.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) hx hy he
    | high =>
      have hk' : 2 ^ (i - 1) ≤ (p - 1) / 2 ^ (128 * m - i) := by
        rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add,
          show i - 1 + (128 * m - i) = 128 * m - 1 by omega]
        omega
      exact forward_hit (D := 2 ^ i) hpp ha₂ (h₁.trans hk') hx hy he
    | low =>
      have h₃ : 128 * m < 2 ^ m := by
        have := ample hm
        have : m ≤ m ^ 3 := Nat.le_self_pow (by decide) _
        omega
      exact reverse_hit hpp hn hi ha₂ hap (hap.trans hu) h₃ hy he
  have hbad : p ∈ badAt B s a i :=
    mem_biUnion.mpr ⟨_, mem_range.mpr hk, mem_biUnion.mpr ⟨_, hr, hh⟩⟩
  apply ho
  apply mem_union_left
  refine mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨i - 2 * m, mem_range.mpr (by omega), ?_⟩⟩
  dsimp only
  rw [Nat.add_sub_of_le hi]
  cases s with
  | square => exact mem_union_left _ (mem_union_left _ hbad)
  | high => exact mem_union_left _ (mem_union_right _ hbad)
  | low => exact mem_union_right _ hbad

end BitRace.EF.Criterion

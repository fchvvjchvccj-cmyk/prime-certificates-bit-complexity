import BitRace.EF.Criterion.RowCost

/-! 一个长度不依赖输入的局部块可以任意编码，且可借用有限状态。
    若恢复前两个系数需要块在行中的下标或访问别的块，此下界不适用。 -/

namespace BitRace.EF.Criterion.Single.Storage

open Finset

variable {p t S m L D T r C : ℕ} [Fact p.Prime] {a c : ZMod p}

noncomputable def adjacent (a c : ZMod p) (t i : ℕ) :=
  (entry a c t i,entry a c t (i+1))

/-- 每个不重叠块只需恢复开头两个系数。短码可标识的有序对至多 D 个。 -/
theorem dictionary (ha : a ≠ 0) (hc : c ≠ 0) (ht : t+1 < p)
    (step : 2 ≤ S) (span : S*m ≤ t) (cost : ℕ → ℕ)
    (cheap : Finset (ZMod p × ZMod p)) (cap : cheap.card ≤ D)
    (short : ∀ j < m, cost j < L → adjacent a c t (S*j) ∈ cheap) :
    L*m ≤ (∑ j ∈ range m, cost j) + L*D := by
  let A := (range m).filter (fun j => cost j < L)
  have low (j : ℕ) (hj : j < m) : S*j < t :=
    (Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < S)).trans_le span
  have hA : A.card ≤ D := by
    refine le_trans (card_le_card_of_injOn (fun j => adjacent a c t (S*j)) ?_ ?_) cap
    · intro j hj
      obtain ⟨mem,lt⟩ := mem_filter.mp hj
      exact short j (mem_range.mp mem) lt
    · intro i hi j hj eq
      have same : S*i = S*j := neighboring ha hc ht
        (low i (mem_range.mp (mem_filter.mp hi).1))
        (low j (mem_range.mp (mem_filter.mp hj).1)) (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      exact Nat.eq_of_mul_eq_mul_left (by omega) same
  have charge : ∀ j ∈ range m, L ≤ cost j + if cost j < L then L else 0 := by
    intro j _
    split <;> omega
  have counted := sum_le_sum charge
  rw [sum_const,card_range,smul_eq_mul,mul_comm m,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul,mul_comm _ L] at counted
  exact counted.trans (Nat.add_le_add_left (Nat.mul_le_mul_left L hA) _)

/-- 同一行可另选自己的码表。标签范围可包含状态、界符模式和所有短码。
    下面没有假定必须用固定宽度保存普通剩余类。 -/
theorem local_code (ha : a ≠ 0) (hc : c ≠ 0) (ht : t+1 < p)
    (step : 2 ≤ S) (hb : 65 ≤ p.size) (slack : C ≤ p.size)
    (hr : limit p.size < r) (cross : r ≤ 2*t+1)
    (room : 48*S*(D+2) ≤ p.size)
    (cost : ℕ → ℕ) (tag : ℕ → ℕ) (decode : ℕ → ZMod p × ZMod p)
    (cheap : ∀ j < t/S, cost j < 48*S →
      tag j < D ∧ decode (tag j) = adjacent a c t (S*j))
    (pay : (∑ j ∈ range (t/S), cost j) ≤ T) :
    CM.U p.size + C < T := by
  have bound := dictionary (D := D) (L := 48*S) ha hc ht step (Nat.mul_div_le t S)
    cost ((range D).image decode) (card_image_le.trans (card_range _).le)
    (fun j hj h => mem_image.mpr ⟨_,mem_range.mpr (cheap j hj h).1,(cheap j hj h).2⟩)
  have edge : t < S*(t/S+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div t S
    have := Nat.mod_lt t (by omega : 0 < S)
    omega
  have large : p.size^2 ≤ 24*t+12 := by
    have h : p.size^2 ≤ (p.size+10)^2 := Nat.pow_le_pow_left (by omega) _
    unfold limit at hr
    omega
  have h : p.size^2 ≤ T := by
    have h₁ := Nat.mul_le_mul_right p.size hb
    nlinarith only [room,edge,bound,pay,large,h₁,hb,Nat.zero_le S]
  have u := CM.U_lt_mul_pred hb
  rw [Nat.mul_sub,mul_one,← sq] at u
  omega

end BitRace.EF.Criterion.Single.Storage

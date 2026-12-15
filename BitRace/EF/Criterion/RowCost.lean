import BitRace.EF.Criterion.RowSigned

/-! 即使允许每个系数任取正负、删除高位零且不记录分隔符，
    第一条平移的一个中间向量也已超出限时。本节不适用于按公式表示整行。 -/

namespace BitRace.EF.Criterion.Single.Storage

open Finset

variable {p t i j k b r T C : ℕ} [Fact p.Prime] {c : ZMod p}

set_option exponentiation.threshold 2100 in
theorem space (hb : 2048 ≤ b) : 8*b^2*2^1850 ≤ 2^(b-1) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [show b+1-1 = b-1+1 by omega,pow_succ]
    have small : (b+1)^2 ≤ 2*b^2 := by nlinarith
    calc
      _ ≤ 8*(2*b^2)*2^1850 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
      _ = 8*b^2*2^1850*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem ramp (hc : c ≠ 0) (ht : t < p) (fit : 2*t*2^1850 ≤ p)
    (edge : 4*(i+j) ≤ t) (small : ∀ d ≤ j, weight c t (i+d) ≤ 1850) :
    3*j+1 ≤ 2*weight c t (i+j) := by
  have rise : 3^j ≤ magnitude (entry 1 c t (i+j)) := by
    induction j with
    | zero => exact positive hc ht (by omega)
    | succ j ih =>
      rw [pow_succ',← Nat.add_assoc]
      exact (Nat.mul_le_mul_left 3 (ih (by omega) (fun d hd => small d (by omega)))).trans
        (grow c (by omega) (small _ (by omega)) (small (j+1) le_rfl) fit)
  have high : (2:ℕ)^(3*j) < 2^(2*weight c t (i+j)) := by
    rw [pow_mul,mul_comm 2 (weight c t (i+j)),pow_mul]
    have h := Nat.lt_size_self (magnitude (entry 1 c t (i+j)))
    refine (Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 3^2) j).trans_lt ?_
    rw [pow_right_comm]
    exact Nat.pow_lt_pow_left (rise.trans_lt h) (by decide)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp high

theorem segment (hc : c ≠ 0) (ht : t < p) (fit : 2*t*2^1850 ≤ p)
    (edge : 4*(i+50) ≤ t) :
    1850 ≤ ∑ j ∈ range 50, weight c t (i+j) := by
  by_cases h : ∀ j < 50, weight c t (i+j) ≤ 1850
  · have sum := sum_le_sum (s := range 50) (f := fun j => 3*j+1)
      (g := fun j => 2*weight c t (i+j)) (by
        intro j hj
        rw [mem_range] at hj
        exact ramp hc ht fit (by omega) (fun d hd => h d (by omega)))
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_id,sum_const,card_range,
      smul_eq_mul] at sum
    omega
  · push Not at h
    obtain ⟨j,hj,large⟩ := h
    exact large.le.trans (single_le_sum (f := fun j => weight c t (i+j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))

theorem wing (hc : c ≠ 0) (ht : t < p) (fit : 2*t*2^1850 ≤ p)
    (edge : 200*k ≤ t) : 1850*k ≤ ∑ i ∈ range (50*k), weight c t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,sum_range_add]
    exact Nat.add_le_add (ih (by omega)) (segment hc ht fit (by omega))


/-- 小系数相邻时，平方后的位数一次至少增加三位。
    用不超过 144² 的势抵消每轮 70 位的均摊下界，免去分块边缘损失。 -/
noncomputable def level (c : ZMod p) (t i : ℕ) :=
  (magnitude (entry 1 c t i)^2).size

noncomputable def reserve (c : ZMod p) (t i : ℕ) :=
  (144-level c t i)^2

theorem level_le (c : ZMod p) (t i : ℕ) : level c t i ≤ 2*weight c t i := by
  let v := magnitude (entry 1 c t i)
  apply Nat.size_le.mpr
  rw [mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self v) (by decide)

theorem level_ge (c : ZMod p) (t i : ℕ) : weight c t i ≤ level c t i :=
  Nat.size_le_size (Nat.le_self_pow (by decide) _)

theorem level_growth (hc : c ≠ 0) (ht : t < p) (hi : 4*(i+1) ≤ t)
    (h₁ : weight c t i ≤ 1850) (h₂ : weight c t (i+1) ≤ 1850)
    (fit : 2*t*2^1850 ≤ p) :
    level c t i + 3 ≤ level c t (i+1) := by
  let v := magnitude (entry 1 c t i)
  have hv : 0 < (v^2).size := Nat.size_pos.mpr (pow_pos (positive hc ht (by omega)) 2)
  have h : 2^((v^2).size-1) ≤ v^2 := Nat.lt_size.mp (by omega)
  change (v^2).size + 2 < _
  apply Nat.lt_size.mpr
  rw [show (v^2).size + 2 = (v^2).size - 1 + 3 by omega,pow_add,mul_comm]
  exact (Nat.mul_le_mul (by decide : (2:ℕ)^3 ≤ 3^2) h).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left (grow c hi h₁ h₂ fit) 2)

theorem amortize (hc : c ≠ 0) (ht : t < p) (hi : 4*(i+1) ≤ t)
    (fit : 2*t*2^1850 ≤ p) :
    840 + reserve c t (i+1) ≤ 12*weight c t i + reserve c t i := by
  have next : reserve c t (i+1) ≤ 144^2 :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  by_cases h₁ : weight c t i ≤ 1850
  case neg => omega
  have lo := level_le c t i
  have prev : level c t i + 3 ≤ level c t (i+1) ∨ 144 ≤ level c t (i+1) := by
    by_cases h₂ : weight c t (i+1) ≤ 1850
    · exact Or.inl (level_growth hc ht hi h₁ h₂ fit)
    · have := level_ge c t (i+1)
      right
      omega
  unfold reserve
  by_cases small : 141 ≤ level c t i
  · rw [Nat.sub_eq_zero_of_le (by omega : 144 ≤ level c t (i+1))]
    omega
  · let x := 144-level c t i
    let y := 144-level c t (i+1)
    have diff : y+3 ≤ x := by unfold x y; omega
    have square := Nat.pow_le_pow_left diff 2
    change 840+y^2 ≤ 12*weight c t i + x^2
    by_cases wide : 70 ≤ weight c t i
    · nlinarith
    · have hx : 144 ≤ x+2*weight c t i := by unfold x; omega
      have lower := Nat.pow_le_pow_left (by omega : y ≤ x-3) 2
      have pos : 3 ≤ x := by omega
      have step := congrArg (fun d : ℕ => d^2) (Nat.sub_add_cancel pos)
      nlinarith only [hx,lower,step,Nat.sub_add_cancel pos]


theorem quarter (hc : c ≠ 0) (ht : t < p) (fit : 2*t*2^1850 ≤ p)
    (edge : 4*k ≤ t) :
    840*k + reserve c t k ≤ 12*(∑ i ∈ range k, weight c t i) + reserve c t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ]
    have := ih (by omega)
    have := amortize hc ht edge fit
    omega

theorem signed_quarter (hc : c ≠ 0) (ht : t < p) (hb : 2048 ≤ p.size)
    (hr : limit p.size < r) (step : r ≤ 2*t+1) (slack : C ≤ p.size) :
    CM.U p.size + C < ∑ i ∈ range (t/4), weight c t i := by
  have large : p.size^2 ≤ 24*t+12 := by
    have h : p.size^2 ≤ (p.size+10)^2 := Nat.pow_le_pow_left (by omega) _
    unfold limit at hr
    omega
  by_cases hi : 4*p.size^2 ≤ t
  · have each : ∀ i ∈ range (t/4), 1 ≤ weight c t i := by
      intro i h
      rw [mem_range] at h
      exact Nat.size_pos.mpr (positive hc ht (by omega))
    have total := sum_le_sum each
    rw [sum_const,card_range,smul_eq_mul,mul_one] at total
    have h := CM.U_lt_mul_pred (show 65 ≤ p.size by omega)
    rw [Nat.mul_sub,mul_one,← sq] at h
    omega
  have fit : 2*t*2^1850 ≤ p := by
    apply le_trans _ ((space hb).trans (Nat.lt_size.mp (by omega)))
    exact Nat.mul_le_mul_right _ (by omega)
  have z := quarter (k := t/4) hc ht fit (by omega)
  have start : reserve c t 0 ≤ 144^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have sqb : 2048*p.size ≤ p.size^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb
  have u := CM.U_upper p.size
  omega

theorem any_signed (hc : c ≠ 0) (ht : t < p) (hb : 2048 ≤ p.size)
    (hr : limit p.size < r) (step : r ≤ 2*t+1) (slack : C ≤ p.size)
    (code : ℕ → ℕ) (ok : ∀ i < t/4,
      (code i : ZMod p) = entry 1 c t i ∨ (code i : ZMod p) = -entry 1 c t i)
    (paid : ∑ i ∈ range (t/4), (code i).size ≤ T) :
    CM.V p.size + C < T := by
  apply lt_of_le_of_lt (Nat.add_le_add_right (CM.V_le_U _) _)
  apply (signed_quarter hc ht hb hr step slack).trans_le
  refine (sum_le_sum ?_).trans paid
  exact fun i hi => Nat.size_le_size (minimal (ok i (mem_range.mp hi)))

end BitRace.EF.Criterion.Single.Storage

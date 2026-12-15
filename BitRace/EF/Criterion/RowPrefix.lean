import BitRace.EF.Criterion.SingleFast

/-! 任何从一次幂出发、逐项相乘推进指数的算法，在第一次跨过 r 时，
    至少一个输入是次数不足 r 的长行。这里只讨论这类显式幂链。 -/

namespace BitRace.EF.Criterion.Single.Storage

open UniformPair Polynomial Finset

variable {r t p i j : ℕ}

/-- 已计算的指数集合对所选分解封闭。允许共享前驱，只计其中一项。 -/
theorem crosses {S : ℕ → Prop}
    (step : ∀ e, S e → 2 ≤ e → ∃ i j, S i ∧ S j ∧ 0 < i ∧ 0 < j ∧ i+j = e)
    (hr : 2 ≤ r) (ht : r ≤ t) (endp : S t) :
    ∃ v, S v ∧ v < r ∧ r ≤ 2*v := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ⟨i,j,si,sj,hi,hj,e⟩ := step _ endp (hr.trans ht)
    rcases lt_or_ge i r with h|h
    · rcases lt_or_ge j r with g|g
      · by_cases hh : r ≤ 2*i
        · exact ⟨i,si,h,hh⟩
        · exact ⟨j,sj,g,by omega⟩
      · exact ih j (by omega) g sj
    · exact ih i (by omega) h si

/-- 高位优先的连续二进制前缀。 -/
theorem binary (hr : 2 ≤ r) (ht : r ≤ t) :
    ∃ j : ℕ, t/2^j < r ∧ r ≤ 2*(t/2^j)+1 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases lt_or_ge (t/2) r with small | big
    · exact ⟨1,by rw [pow_one]; exact small,by rw [pow_one]; omega⟩
    obtain ⟨j,hj⟩ := ih (t/2) (by omega) big
    exact ⟨j+1,by rw [pow_succ',← Nat.div_div_eq_div_mul]; exact hj⟩

section Row

variable [Fact p.Prime] {a c : ZMod p}

noncomputable def entry (a c : ZMod p) (t i : ℕ) : ZMod p :=
  c * ((X + C a)^t : Polynomial (ZMod p)).coeff i

theorem entry_ne (ha : a ≠ 0) (hc : c ≠ 0) (ht : t < p) (hi : i ≤ t) :
    entry a c t i ≠ 0 := by
  rw [entry,coeff_X_add_C_pow]
  apply mul_ne_zero hc
  apply mul_ne_zero (pow_ne_zero _ ha)
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  intro hd
  have hp := Fact.out (p := Nat.Prime p)
  apply ht.not_ge
  rw [← hp.dvd_factorial,← Nat.choose_mul_factorial_mul_factorial hi]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

theorem relation (a c : ZMod p) (hi : i < t) :
    entry a c t (i+1) * (↑(i+1:ℕ) * a) = entry a c t i * ↑(t-i) := by
  have hh := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq t i)
  simp only [Nat.cast_mul] at hh
  simp only [entry,coeff_X_add_C_pow,show t-i = t-(i+1)+1 by omega,pow_succ a]
  rw [show ↑(t-(i+1)+1 : ℕ) = (↑(t-i) : ZMod p) by congr 1; omega]
  linear_combination c * a^(t-(i+1)) * a * hh

/-- 相邻两个系数决定序号。解码器可以知道模数、底数、次数和共同缩放 c。 -/
theorem neighboring (ha : a ≠ 0) (hc : c ≠ 0) (ht : t+1 < p)
    (hi : i < t) (hj : j < t) (he : entry a c t i = entry a c t j)
    (he' : entry a c t (i+1) = entry a c t (j+1)) : i = j := by
  have h₁ := relation a c hi
  have h₂ := relation a c hj
  rw [he,he',Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] at h₁
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hj.le] at h₂
  have e : (entry a c t j * ↑(t+1 : ℕ)) * ((i : ZMod p)-j) = 0 := by
    rw [Nat.cast_add,Nat.cast_one]
    linear_combination (j+1 : ZMod p) * h₁ - (i+1 : ZMod p) * h₂
  have h₃ : (↑(t+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ht
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (entry_ne ha hc (by omega) hj.le) h₃))
  exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp hh).eq_of_lt_of_lt (by omega) (by omega)

/-- 在首次达到 r 次之前，循环幂的实体向量就是通常多项式的系数。
    即使之后的终行高度稀疏，之前这条中间行仍属于上述情形。 -/
theorem vector (hr : 0 < r) (ht : t < r) (x : ℕ) (hx : x < p)
    (c : ZMod p) (i : Fin r) :
    c * ((vecPow p (lin p r (p-x) 1) t).get i : ZMod p) =
      entry (x : ZMod p) c t i.val := by
  have hp := (Fact.out (p := Nat.Prime p)).pos
  have hv : red p r (poly p (power p (lin p r (p-x) 1) t)) =
      red p r ((X+C (x : ZMod p))^t) := by
    rw [red_power hp hr,red_lin hp hr,pow_one,Nat.cast_sub hx.le,
      CharP.cast_eq_zero,zero_sub,map_neg,sub_neg_eq_add,map_pow]
  have he : poly p (power p (lin p r (p-x) 1) t) = (X+C (x : ZMod p))^t := by
    by_contra bad
    have mon : (X ^ r - 1 : Polynomial (ZMod p)).Monic := by
      simpa only [map_one] using monic_X_pow_sub_C (1 : ZMod p) hr.ne'
    have low := mon.natDegree_le_of_dvd (sub_ne_zero.mpr bad) (AdjoinRoot.mk_eq_mk.mp hv)
    have exactDeg : (X ^ r - 1 : Polynomial (ZMod p)).natDegree = r := by
      simpa only [map_one] using natDegree_X_pow_sub_C (n := r) (1 : ZMod p)
    rw [exactDeg] at low
    apply low.not_gt
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt (poly_small p hr _)
    simpa only [natDegree_pow,natDegree_X_add_C,mul_one] using ht
  rw [entry,← he,poly_coeff,vecPow_eq,Vector.get_ofFn]

end Row

end BitRace.EF.Criterion.Single.Storage

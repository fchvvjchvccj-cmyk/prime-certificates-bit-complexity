import Mathlib

namespace BitRace.Replay.Composite

variable {n F u x y L s p j : ℕ}

/-- 只需一个非平凡的余类除数，允许它是合数。 -/
def Visible (n F : ℕ) : Prop :=
  ∃ d, 1 < d ∧ d < n ∧ d ∣ n ∧ F ∣ d - 1

/-- 与 E0a 的 Forced 逐项相同。 -/
theorem visible_of_forced (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (h : ∀ d : ℕ, d.Prime → d ∣ n → d^2 ≤ n → F ∣ d - 1) : Visible n F := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have ht := Nat.minFac_sq_le_self (by omega) hc
  have := hp.two_le
  exact ⟨_, hp.one_lt, by nlinarith, Nat.minFac_dvd n, h _ hp (Nat.minFac_dvd n) ht⟩

theorem split_visible (hu : n = F*u+1) (hv : Visible n F) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = (F*x+1)*(F*y+1) := by
  obtain ⟨d, hd, hs, ⟨e, he⟩, ⟨x,hx⟩⟩ := hv
  have hx' : d = F*x+1 := by omega
  have he' : 1 < e := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  have hm : 1 ≡ e [MOD F] := by
    have h₁ : 1 ≡ n [MOD F] := by simp [hu, Nat.ModEq]
    have h₂ := ((Nat.modEq_iff_dvd' hd.le).mpr (show F ∣ d-1 from ⟨x,hx⟩)).mul_right e
    rw [one_mul, ← he] at h₂
    exact h₁.trans h₂.symm
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' he'.le).mp hm
  have hy' : e = F*y+1 := by omega
  have h₁ : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx'; omega)
  have h₂ : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hy'; omega)
  rw [hx', hy'] at he
  rcases le_total x y with h | h
  · exact ⟨x,y,h₁,h,he⟩
  · exact ⟨y,x,h₂,h,he.trans (mul_comm _ _)⟩

/-- 保留奇偶校验，避免自然数截断减法把负判别式当成零。 -/
def Roots (s p : ℕ) : Prop :=
  0 < p ∧ ∃ d : ℕ, d^2 + 4*p = s^2 ∧ d % 2 = s % 2

theorem roots_iff : Roots s p ↔ ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ s = x+y ∧ p = x*y := by
  constructor
  · rintro ⟨hp,d,he,hm⟩
    have lt : d < s := by nlinarith
    refine ⟨(s-d)/2,(s+d)/2,by omega,by omega,by omega,?_⟩
    have h₁ : 2*((s-d)/2)+d = s := by omega
    have h₂ : 2*((s+d)/2) = s+d := by omega
    have h₃ := congrArg (fun z : ℕ => z * (2*((s+d)/2))) h₁
    nlinarith [congrArg (fun z : ℕ => z*s) h₂, congrArg (fun z : ℕ => z*d) h₂]
  · rintro ⟨x,y,hx,hy,rfl,rfl⟩
    exact ⟨by have := lt_of_lt_of_le hx hy; positivity, y-x,
      by nlinarith [Nat.sub_add_cancel hy], by omega⟩

/-- 用正余数 1..F 表示和。商必须严格大于借位量。 -/
def Hit (F u j : ℕ) : Prop :=
  j < (u-1)/F ∧ Roots ((u-1)%F+1+F*j) ((u-1)/F-j)

theorem hit_sound (hf : 0 < F) (hu : n = F*u+1) (h : Hit F u j) :
    Visible n F ∧ ¬ n.Prime := by
  obtain ⟨hj,hr⟩ := h
  obtain ⟨x,y,hx,hy,hs,hp⟩ := roots_iff.mp hr
  have h₁ := Nat.mod_add_div (u-1) F
  have h₂ : (u-1)/F = x*y+j := by omega
  rw [h₂, mul_add] at h₁
  have h₃ : u = F*(x*y)+(x+y) := by
    have : 0 < F*(x*y) := by have := lt_of_lt_of_le hx hy; positivity
    omega
  have he : n = (F*x+1)*(F*y+1) := by rw [hu,h₃]; ring
  have hd : 1 < F*x+1 := Nat.lt_add_of_pos_left (Nat.mul_pos hf hx)
  have lt : F*x+1 < n := by
    rw [he]
    exact lt_mul_of_one_lt_right (by omega)
      (Nat.lt_add_of_pos_left (Nat.mul_pos hf (hx.trans_le hy)))
  have dv : F*x+1 ∣ n := ⟨_,he⟩
  exact ⟨⟨_,hd,lt,dv,by simp⟩, fun hn => by
    rcases (Nat.dvd_prime hn).mp dv with h|h <;> omega⟩

theorem hit_of_range (hf : 0 < F) (hu : n = F*u+1)
    (hx : 0 < x) (hy : x ≤ y) (he : n = (F*x+1)*(F*y+1))
    (lo : F*j < x+y) (hi : x+y ≤ F*j+F) : Hit F u j := by
  have eq : u = F*(x*y)+(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hf
    apply Nat.add_right_cancel (m := 1)
    rw [← hu, he]
    ring
  let r := x+y-1-F*j
  have hr : r < F := by unfold r; omega
  have hd : u-1 = r + F*(x*y+j) := by
    unfold r
    rw [mul_add]
    omega
  unfold Hit
  rw [hd, Nat.add_mul_div_left _ _ hf, Nat.div_eq_of_lt hr, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hr, zero_add, Nat.add_sub_cancel]
  have hxy : 0 < x*y := by have := lt_of_lt_of_le hx hy; positivity
  exact ⟨by omega, roots_iff.mpr ⟨x,y,hx,hy,by unfold r; omega,rfl⟩⟩

theorem product_bound (he : n = (F*x+1)*(F*y+1)) (hn : n < F^3*L) :
    x*y < F*L := by
  by_contra! h
  nlinarith only [he, hn, Nat.mul_le_mul_left (F^2) h, Nat.zero_le (F*x), Nat.zero_le (F*y)]

/-- k ≤ 6 时只需一次判别式，正余数也包括和恰等于 F 的边界。 -/
theorem cubic (hf : 0 < F) (hu : n = F*u+1) (hn : n < F^3) :
    Visible n F ↔ Hit F u 0 := by
  refine ⟨fun h => ?_,fun h => (hit_sound hf hu h).1⟩
  obtain ⟨x,y,hx,hy,he⟩ := split_visible hu h
  have hp := product_bound he (L := 1) (by simpa using hn)
  apply hit_of_range hf hu hx hy he
  · simp; omega
  · simp
    nlinarith

/-- 两个进位覆盖 x ≥ L 的全部候选，只需另外排除短前缀。 -/
theorem two_carries (hf : 0 < F) (hu : n = F*u+1) (hn : n < F^3*L)
    (hv : Visible n F) :
    Hit F u 0 ∨ Hit F u 1 ∨ ∃ x, 0 < x ∧ x < L ∧ F*x+1 ∣ n ∧ F*x+1 < n := by
  obtain ⟨x,y,hx,hy,he⟩ := split_visible hu hv
  by_cases h : x < L
  · right; right
    have : 0 < y := by omega
    have : 0 < F*y := by positivity
    exact ⟨x,hx,h,⟨_,he⟩,by rw [he]; nlinarith⟩
  have hp := product_bound he hn
  have h₁ : y < F := by
    by_contra! h₂
    nlinarith [Nat.mul_le_mul (le_of_not_gt h) h₂]
  by_cases hs : x+y ≤ F
  · left; apply hit_of_range hf hu hx hy he <;> simp <;> omega
  · right; left; apply hit_of_range hf hu hx hy he <;> simp <;> omega

theorem scale_cubic {k R : ℕ} (hr : 1 ≤ R) (hk : k ≤ 6)
    (hn : n < R^(4*k)) (hf : R^(k+2) ≤ F) : n < F^3 := by
  refine hn.trans_le (le_trans ?_ (Nat.pow_le_pow_left hf 3))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hr (by omega)

theorem scale_prefix {k R : ℕ} (hk : 6 ≤ k)
    (hn : n < R^(4*k)) (hf : R^(k+2) ≤ F) : n < F^3 * R^(k-6) := by
  refine hn.trans_le (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf 3)))
  rw [← pow_mul, ← pow_add, show (k+2)*3+(k-6) = 4*k by omega]

/-- 直接接收素数幂阶在某个素因子上可见的结论。 -/
theorem visible_of_order (hc : ¬ n.Prime) (hn : 2 ≤ n)
    (h : ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ F ∣ d-1) : Visible n F := by
  obtain ⟨d,hp,hd,hf⟩ := h
  exact ⟨d,hp.one_lt,lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
    (fun he => hc (he ▸ hp)),hd,hf⟩

/-- 三个或更多同余因子时，每个单因子均落入下段。 -/
theorem triple_prefix {a b c : ℕ}
    (he : n = (F*a+1)*(F*b+1)*(F*c+1)) (hn : n < F^3*L) : a*b*c < L := by
  by_contra! h
  have ht : F*a*(F*b)*(F*c) ≤ n := by
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  nlinarith only [ht, hn, Nat.mul_le_mul_left (F^3) h]

end BitRace.Replay.Composite

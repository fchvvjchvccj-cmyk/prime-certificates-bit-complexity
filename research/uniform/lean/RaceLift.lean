import RaceSlots

/-! 第三十九轮，整基提升所需的带零纤维修正的卷积关系。 -/
namespace BitRace.Lift

theorem spare (all used : Finset ℕ) (five : all.card = 5)
    (sub : used ⊆ all) (few : used.card ≤ 3) :
    ∃ f ∈ all \ used, ∃ g ∈ all \ used, f ≠ g := by
  apply Finset.one_lt_card.mp
  rw [Finset.card_sdiff_of_subset sub, five]
  omega

theorem stop {x y z t B : ℕ} (a : t ≤ x) (b : t ≤ y) (c : t ≤ z)
    (budget : B ≤ t^3) : B ≤ x*y*z := by
  rw [show t^3 = t*t*t by ring] at budget
  exact budget.trans (Nat.mul_le_mul (Nat.mul_le_mul a b) c)

theorem projected {m h d e : ℕ} (odd : m.Coprime 2) (cop : m.Coprime h)
    (active : m ∣ e) (signed : e ∣ h*d*2) (upper : d ∣ m) : d = m := by
  apply Nat.dvd_antisymm upper
  exact cop.dvd_of_dvd_mul_left (odd.dvd_of_dvd_mul_right (active.trans signed))

theorem layers {M : Type*} [CommMonoid M] (a : ℕ → M) (s f : ℕ) :
    (∏ j ∈ Finset.range s, ∏ i ∈ Finset.range f, a (i*s+j)) =
    ∏ k ∈ Finset.range (f*s), a k := by
  rw [Finset.prod_comm]
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Finset.prod_range_succ, ih, Nat.succ_mul, Finset.prod_range_add]

theorem unique {a b B q : ℤ} (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B)
    (big : 2*B < q) (same : a ≡ b [ZMOD q]) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Int.le_of_dvd (show 0 < b-a by omega) same.dvd
    omega
  · exact h
  · have := Int.le_of_dvd (show 0 < a-b by omega) same.symm.dvd
    omega

variable {K R : Type*} [Field K] [Fintype K] [CommRing R]

def gauss (A ψ : K → R) : R := ∑ x, A x * ψ x

theorem absorb (C ψ : K → R) (cm : ∀ x y, C (x*y) = C x*C y)
    (cz : C 0 = 0) (pz : ψ 0 = 1) (ps : ∑ x, ψ x = 0) :
    (∑ x, C x) * gauss C ψ = -(∑ x, C x) := by
  classical
  have step (y : K) :
      (∑ x, C x) * (C y * ψ y) =
      (∑ x, C x) * ψ y - (if y = 0 then (∑ x, C x) else 0) := by
    by_cases hy : y = 0
    · simp [hy, cz, pz]
    have aux : (∑ x, C x) * C y = (∑ x, C x) := by
      rw [Finset.sum_mul]
      simp_rw [←cm]
      exact Equiv.sum_comp (Equiv.mulRight₀ y hy) C
    rw [←mul_assoc, aux, ite_eq_right hy, sub_zero]
  unfold gauss
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum, ps]
  simp

theorem fiber (A B ψ : K → R) (am : ∀ x y, A (x*y) = A x*A y)
    (bm : ∀ x y, B (x*y) = B x*B y) (az : A 0 = 0) (pz : ψ 0 = 1)
    [DecidableEq K] (s : K) :
    (∑ x, A x*B (s-x)*ψ s) =
    (∑ z, A z*B (1-z)) * (A s*B s*ψ s) +
      (if s = 0 then B (-1)*(∑ x, A x*B x) else 0) := by
  by_cases hs : s = 0
  · simp only [hs, pz, az, zero_mul, mul_zero, zero_add, ite_true, zero_sub, mul_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [show -x = (-1)*x by ring, bm]
    ring
  rw [ite_eq_right hs, add_zero, ←Equiv.sum_comp (Equiv.mulLeft₀ s hs) (fun x => A x*B (s-x)*ψ s),
      Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  change A (s*z)*B (s-s*z)*ψ s = _
  rw [show s-s*z = s*(1-z) by ring, am, bm]
  ring

/-- 允许平凡特征，也允许两特征之积平凡。目标环可以有零因子。 -/
theorem corrected (A B ψ : K → R) (am : ∀ x y, A (x*y) = A x*A y)
    (bm : ∀ x y, B (x*y) = B x*B y) (az : A 0 = 0) (pz : ψ 0 = 1)
    (pm : ∀ x y, ψ (x+y) = ψ x*ψ y) (ps : ∑ x, ψ x = 0) :
    gauss A ψ * gauss B ψ =
    ((∑ z, A z*B (1-z)) - B (-1)*(∑ x, A x*B x)) * gauss (fun x => A x*B x) ψ := by
  classical
  have aux := absorb (fun x => A x*B x) ψ
    (by intro x y; rw [am,bm]; ring) (by simp [az]) pz ps
  calc
    _ = ∑ x, ∑ s, A x * B (s-x) * ψ s := by
      unfold gauss
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, ←Equiv.sum_comp (Equiv.addLeft x) (fun s => A x*B (s-x)*ψ s)]
      apply Finset.sum_congr rfl
      intro y _
      change _ = A x * B (x+y-x) * ψ (x+y)
      rw [pm, add_sub_cancel_left]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [fiber A B ψ am bm az pz]
      rw [Finset.sum_add_distrib, ←Finset.mul_sum, sub_mul, mul_assoc (B (-1)), aux]
      simp [gauss]

/-- 零频投影有 U²=tU，且乘任何单项式都不变。 -/
theorem cyclicInverse (G H z w u h r inv : R)
    (back : G*H = r*z-h*u) (one : r*inv = 1) (zw : z*w = 1)
    (zu : z*u = u) (wu : w*u = u) (uu : h*(u*u) = (r-1)*u) :
    G * (H * ((w+h*u)*inv)) = 1 := by
  have hprod : (r*z-h*u)*(w+h*u) = r := by
    calc
      _ = r*(z*w) + r*h*(z*u) - h*(w*u) - h*(h*(u*u)) := by ring
      _ = _ := by rw [zw,zu,wu,uu]; ring
  rw [←mul_assoc, back, ←mul_assoc, hprod, one]

/-- 在平方零误差层只需一阶展开。 -/
theorem squareZero (x y : R) (h : y*y = 0) (k : ℕ) :
    (x+y)^(k+1) = x^(k+1) + (k+1:R)*x^k*y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+y), ih, add_mul, mul_assoc _ y (x+y), mul_add y, h,
        add_zero, Nat.cast_succ, pow_succ x (k+1), pow_succ x k]
    ring

theorem hensel (x c v : R) (k : ℕ)
    (err : (x^(k+1)-c)*(x^(k+1)-c) = 0)
    (approx : ((k+1:R)*x^k*v-1)*(x^(k+1)-c) = 0) :
    (x-v*(x^(k+1)-c))^(k+1) = c := by
  have h : (-(v*(x^(k+1)-c)))*(-(v*(x^(k+1)-c))) = 0 := by
    calc
      _ = v^2*((x^(k+1)-c)*(x^(k+1)-c)) := by ring
      _ = 0 := by rw [err,mul_zero]
  rw [sub_eq_add_neg x, squareZero x _ h]
  linear_combination -approx

/-- 三个容器的整数容量损失严格小于三。 -/
theorem packing {a b c k : ℕ} {x y z : ℚ}
    (ha : x < a+1) (hb : y < b+1) (hc : z < c+1)
    (room : (k:ℚ)+2 ≤ x+y+z) : k ≤ a+b+c := by
  have h : (k:ℚ) < (a:ℚ)+b+c+1 := by linarith
  have h' : k < a+b+c+1 := by exact_mod_cast h
  omega

theorem crossover (a : ℚ) (lo : 0 ≤ a) (hi : a ≤ 17/20) :
    (a ≤ 3/10 → 3/10*(1+2*a) ≤ a+3/10 ∧ 2*a ≤ a+3/10) ∧
    (3/10 ≤ a → 3/8*(1+2*a) ≤ a+3/10 ∧ 5/8*(1+2*a)-a ≥ a-3/20) ∧
    2+a+(1-(a-3/20)) = 63/20 ∧ 2+(2-a+(a+3/10))/2 = 63/20 := by
  constructor
  · intro h
    constructor <;> linarith
  constructor
  · intro h
    constructor <;> linarith
  constructor <;> ring

#print axioms cyclicInverse
#print axioms squareZero
#print axioms hensel
#print axioms packing
#print axioms crossover
#print axioms spare
#print axioms stop
#print axioms projected
#print axioms layers
#print axioms unique
#print axioms absorb
#print axioms fiber
#print axioms corrected
end BitRace.Lift

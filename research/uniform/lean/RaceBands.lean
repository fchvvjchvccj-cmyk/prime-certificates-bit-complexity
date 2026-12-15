import RacePeriod

/-! 第三十七轮。分档覆盖、线性门槛、保阶和矩阵倍增的局部接口。 -/
namespace BitRace.Bands

theorem cover {u x : ℕ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ i : ℕ, u * 2^i ≤ x ∧ x < 2 * (u * 2^i) := by
  have ex : ∃ i : ℕ, x < u * 2^i :=
    ⟨x, lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ hu)⟩
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he, pow_zero, mul_one] at h; omega
  | succ i =>
    have hh := Nat.find_min ex (show i < Nat.find ex by omega)
    rw [he, pow_succ, ←mul_assoc, mul_comm _ 2] at h
    exact ⟨i, le_of_not_gt hh, h⟩

theorem keep {t z n l : ℕ} (ht : t.Prime) (hz : ¬t ∣ z) (hn : n ∣ t*z)
    (pos : 0 < n) (hl : l ≤ n) (hl' : l ≤ t) :
    l ≤ n / Nat.gcd n (if t ∣ n then z else t) := by
  split
  next div =>
    obtain ⟨u, hu⟩ := div
    rw [hu] at hn hl ⊢
    have hd := Nat.dvd_of_mul_dvd_mul_left ht.pos hn
    obtain ⟨v, hv⟩ := hd
    have g : Nat.Coprime t v := ht.coprime_iff_not_dvd.mpr
      (fun H => hz (hv.symm ▸ dvd_mul_of_dvd_right H u))
    have pu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
    rw [hv, mul_comm t u, Nat.gcd_mul_left, g.gcd_eq_one, mul_one,
        Nat.mul_div_cancel_left _ pu]
    exact hl'
  next div =>
    rw [(ht.coprime_iff_not_dvd.mpr div).symm.gcd_eq_one, Nat.div_one]
    exact hl

theorem central (i : ℕ) : 2^i ≤ Nat.choose (2*i) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have aux : Nat.choose (2*i) i ≤ Nat.choose (2*i+1) i :=
      Nat.choose_le_choose i (by omega)
    have aux' : Nat.choose (2*i) i ≤ Nat.choose (2*i+1) (i+1) := by
      rw [Nat.choose_succ_succ]
      omega
    rw [show 2*(i+1) = 2*i+1+1 by omega, Nat.choose_succ_succ, pow_succ]
    exact le_trans (le_of_eq (mul_two _)) (Nat.add_le_add (ih.trans aux) (ih.trans aux'))

theorem linear {s a cost : ℕ} (sa : s ≤ a) (room : cost < s-1) :
    2^cost < Nat.choose (a+s-1) s := by
  cases s with
  | zero => omega
  | succ i =>
    have many := Nat.choose_le_choose (i+1) (show 2*i+1 ≤ a+(i+1)-1 by omega)
    apply lt_of_lt_of_le _ many
    rw [Nat.choose_succ_succ]
    have hp : (2:ℕ)^cost < 2^i := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hp (le_trans (central i) (Nat.le_add_right _ _))

theorem normRoom {s m j w : ℕ} (p : 0 < m) (hj : 2 < j)
    (small : s*(2*w) ≤ m*j) : m+s*w < m*j := by
  have h := Nat.mul_lt_mul_of_pos_left hj p
  nlinarith

theorem double {M : Type*} [Monoid M] (A v : M) (k i : ℕ) :
    A^k * (A^i * v) = A^(k+i) * v ∧ A^k * A^k = A^(2*k) := by
  rw [pow_add, mul_assoc, two_mul, pow_add]
  exact ⟨rfl,rfl⟩

theorem lift {L : Type*} [Monoid L] (F : L → L) (x c : L)
    (h : ∀ y, F y = c*y) (i : ℕ) : F^[i] x = c^i*x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, h, pow_succ', mul_assoc]

theorem radicand {d j w b : ℕ} (h : b*w^4 ≤ j*d) :
    8*j*b*w^4 ≤ 8*j^2*d := by
  calc
    _ = 8*j*(b*w^4) := by ring
    _ ≤ 8*j*(j*d) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem repeated {t u v r : ℕ} (small : r ≤ t^3) (p : t ≤ u) (q : t ≤ v)
    (pos : 1 < r) (div : t*u*v ∣ r-1) : False := by
  have le := Nat.le_of_dvd (show 0 < r-1 by omega) div
  have h : t^3 ≤ t*u*v := by
    rw [show t^3 = t*t*t by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left t p) q
  omega

/-- 把类数、每纤维核及局部读数三项的乘积接到整数门槛。 -/
theorem contradict {s m p r D w L c k a : ℕ}
    (enough : s ≤ m*p) (hr : r ≤ 2^w)
    (hc : c ≤ r^(4*D)) (hk : k ≤ r^m) (ha : a ≤ 2^L)
    (count : Nat.choose (m*p+s-1) s ≤ c*k*a)
    (room : (4*D+m)*w+L < s-1) : False := by
  have lo := linear enough room
  apply (not_lt_of_ge count)
  apply lt_of_le_of_lt _ lo
  calc
    _ ≤ r^(4*D)*r^m*2^L := Nat.mul_le_mul (Nat.mul_le_mul hc hk) ha
    _ = r^(4*D+m)*2^L := by rw [pow_add]
    _ ≤ (2^w)^(4*D+m)*2^L :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [←pow_mul, mul_comm w, pow_add]

#print axioms contradict
#print axioms radicand
#print axioms repeated
#print axioms cover
#print axioms keep
#print axioms central
#print axioms linear
#print axioms normRoom
#print axioms double
#print axioms lift
end BitRace.Bands

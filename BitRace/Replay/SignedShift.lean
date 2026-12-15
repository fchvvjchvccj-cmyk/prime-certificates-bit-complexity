import BitRace.Replay.Zero

/-! 把 Lucas 平移从单独的互素检查加强为理想相等。即使环含有零因子，
    逐项替换也保持剥除条件和任意累计积的零测试。 -/

namespace BitRace.ShortOrder.Prefix.Shift

variable {R : Type*} [CommRing R] {x y a c : R} {h k q j b : ℕ}

/-- 在带零因子的交换环中只需互相整除。 -/
def Same (x y : R) : Prop := x ∣ y ∧ y ∣ x

theorem Same.symm (e : Same x y) : Same y x := ⟨e.2,e.1⟩

theorem Same.trans {z : R} (e : Same x y) (d : Same y z) : Same x z :=
  ⟨e.1.trans d.1,d.2.trans e.2⟩

theorem Same.zero (e : Same x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro h; exact zero_dvd_iff.mp (h ▸ e.1 : 0 ∣ y)
  · intro h; exact zero_dvd_iff.mp (h ▸ e.2 : 0 ∣ x)

theorem Same.unit (e : Same x y) : IsUnit x ↔ IsUnit y :=
  ⟨isUnit_of_dvd_unit e.2,isUnit_of_dvd_unit e.1⟩

theorem Same.mul {r s : R} (e : Same x y) (f : Same r s) : Same (x*r) (y*s) :=
  ⟨mul_dvd_mul e.1 f.1,mul_dvd_mul e.2 f.2⟩

theorem Same.accumulate (e : Same x y) (c : R) : c*x = 0 ↔ c*y = 0 :=
  (Same.mul (show Same c c from ⟨dvd_refl _,dvd_refl _⟩) e).zero

/-- 两底的 q 次幂相等时，用与 q 互素的 j 次幂作差，生成的理想不变。
    逆指数仅供证明，算法不求模逆。 -/
theorem difference (hq : 1 < q) (hj : j.Coprime q) (h : x^q = y^q) (u : IsUnit y) :
    Same (x-y) (x^j-y^j) := by
  refine ⟨sub_dvd_pow_sub_pow x y _,?_⟩
  obtain ⟨d,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime hj hq
  have dv := sub_dvd_pow_sub_pow (x^j) (y^j) d
  rw [← pow_mul,← pow_mul,← Nat.mod_add_div (j*d) q,eq,pow_add,pow_add,
    pow_one,pow_one,pow_mul,pow_mul,h,← sub_mul] at dv
  obtain ⟨w,hw⟩ := (u.pow q |>.pow (j*d/q)).dvd (a := 1)
  have same := dv.mul_right w
  rwa [mul_assoc,← hw,mul_one] at same

/-- k·h 为总指数。y 是 q 次根的预期值，适用于正根和负根两种模式。 -/
theorem shifted (hq : 1 < q) (hd : q ∣ h) (hj : j.Coprime q)
    (hk : k.Coprime q) (hy : y^k = 1) (hu : IsUnit y)
    (ha : IsUnit a) (root : a^h = y^q) (b : ℕ) :
    Same (a^(k*h/q)-1) (a^(b+j*(h/q))-y^j*a^b) := by
  have hx : (a^(h/q))^q = y^q := by rw [← pow_mul,Nat.div_mul_cancel hd,root]
  have e := (difference hq hk hx hu).symm.trans (difference hq hj hx hu)
  rw [hy] at e
  rw [Nat.mul_div_assoc _ hd,mul_comm k,pow_mul,pow_add,mul_comm j,pow_mul,
    mul_comm (y^j),← mul_sub]
  exact e.trans ⟨dvd_mul_left _ _,(ha.pow b).mul_left_dvd.mpr (dvd_refl _)⟩

/-- 同时替换任意多项。可以为每个奇因子选用不同的平移和乘数。 -/
theorem product {α : Type*} {l : List α} {f g : α → R}
    (eq : ∀ x ∈ l, Same (f x) (g x)) :
    Same (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact ⟨dvd_refl _,dvd_refl _⟩
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (eq x List.mem_cons_self).mul (ih (fun y hy => eq y (List.mem_cons_of_mem _ hy)))

end BitRace.ShortOrder.Prefix.Shift

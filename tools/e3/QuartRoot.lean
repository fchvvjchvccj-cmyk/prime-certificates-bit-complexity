import tools.e3.ForcePrime

/-! 分圆和在任意剩余环中的充要条件。阶结论只在降到素因子之后使用域结构。 -/
namespace BitRace.Quart
open Finset
variable {n p r a : ℕ}

def poly (r a : ℕ) (x : ZMod n) := ∑ i ∈ range r, (x^(r^a))^i

theorem unit_test (co : r.Coprime n) (x : ZMod n) :
    poly r a x=0 ↔ x^(r^(a+1))=1 ∧ IsUnit (x^(r^a)-1) := by
  let z := x^(r^a)
  rw [pow_succ,pow_mul]
  change (∑ i ∈ range r, z^i)=0 ↔ z^r=1 ∧ IsUnit (z-1)
  constructor
  · intro h
    have u := geom_sum_mul z r
    rw [h,zero_mul] at u
    refine ⟨sub_eq_zero.mp u.symm,?_⟩
    have v : (∑ i ∈ range r, ∑ j ∈ range i, z^j) * (z-1) = -(r : ZMod n) := by
      rw [sum_mul]
      simp only [geom_sum_mul,sum_sub_distrib,h,sum_const,card_range,nsmul_eq_mul,mul_one,zero_sub]
    exact isUnit_of_mul_isUnit_right (v.symm ▸ ((ZMod.isUnit_iff_coprime r n).mpr co).neg)
  · rintro ⟨h,u⟩
    apply u.mul_left_eq_zero.mp
    rw [geom_sum_mul,h,sub_self]

theorem local_order (pr : r.Prime) (co : r.Coprime n) (hp : p.Prime) (dv : p ∣ n)
    {x : ZMod n} (pass : poly r a x=0) :
    orderOf (ZMod.castHom dv (ZMod p) x) = r^(a+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,u⟩ := (unit_test co x).mp pass
  let f := ZMod.castHom dv (ZMod p)
  have h1 := congrArg f h
  rw [map_pow,map_one] at h1
  apply orderOf_eq_of_pow_and_pow_div_prime h1
  intro q pq qd
  have qr := ((Nat.dvd_prime pr).mp (pq.dvd_of_dvd_pow qd)).resolve_left pq.ne_one
  rw [qr,pow_succ,Nat.mul_div_cancel _ pr.pos]
  have e := u.map f
  rw [map_sub,map_pow,map_one] at e
  exact sub_ne_zero.mp e.ne_zero

theorem required (pr : r.Prime) (co : r.Coprime n) (hp : p.Prime) (dv : p ∣ n)
    {x : ZMod n} (pass : poly r a x=0) : r^(a+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := local_order pr co hp dv pass
  rw [← eq]
  apply ZMod.orderOf_dvd_card_sub_one
  intro zero
  rw [zero,orderOf_zero] at eq
  have := pr.pos
  exact (by positivity : 0 < r^(a+1)).ne eq

theorem prime_pass (hp : p.Prime) (pr : r.Prime) (co : r.Coprime p) (hd : r^(a+1) ∣ p-1) :
    ∃ x : ZMod p, poly r a x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := Force.cyclic hp hd
  have := pr.pos
  obtain ⟨h,b⟩ := (orderOf_eq_iff (by positivity)).mp hx
  exact ⟨x,(unit_test co x).mpr ⟨h,isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (b _ (Nat.pow_lt_pow_right pr.one_lt (Nat.lt_succ_self _)) (by positivity)))⟩⟩

theorem nine (x : ZMod n) :
    ( ((x^2+x)^2-(x^2-x)^2+2)^2+12 ) = 16*poly 3 1 x := by
  simp [poly,Finset.sum_range_succ]
  ring

theorem old (x : ZMod 4525783922251) : poly 3 1 x ≠ 0 := by
  intro h
  have u := required (by decide : Nat.Prime 3) (by decide)
    (by norm_num : Nat.Prime 4651) (by decide) h
  exact (by decide : ¬3^(1+1) ∣ 4651-1) u

theorem three_field (hp : p.Prime) (odd : Odd p) (co : Nat.Coprime 3 p)
    (z : ZMod p) (eq : z^2+3=0) : 3 ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    simpa using ((ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr odd)).ne_zero
  have good : poly 3 0 ((z-1)/2)=0 := by
    simp [poly,Finset.sum_range_succ]
    field_simp
    linear_combination eq
  exact required (by decide : Nat.Prime 3) co hp dvd_rfl good

end BitRace.Quart

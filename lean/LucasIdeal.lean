import Mathlib

/-! 幂差所生成的主理想。整个证明允许零因子和幂零元。 -/
namespace LucasIdeal
variable {R S : Type*} [CommRing R] [CommRing S] {u v w : R} {M k i j d : ℕ}

def Same (a b : R) := a ∣ b ∧ b ∣ a

theorem Same.span (h : Same u v) : Ideal.span {u} = Ideal.span {v} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.2)
    (Ideal.span_singleton_le_span_singleton.mpr h.1)

theorem Same.zero (h : Same u v) : u = 0 ↔ v = 0 := by
  constructor
  · intro e; exact zero_dvd_iff.mp (e ▸ h.1)
  · intro e; exact zero_dvd_iff.mp (e ▸ h.2)

theorem Same.unit (h : Same u v) : IsUnit u ↔ IsUnit v :=
  ⟨fun a => isUnit_of_dvd_unit h.2 a,fun a => isUnit_of_dvd_unit h.1 a⟩

theorem Same.map (h : Same u v) (f : R →* S) : Same (f u) (f v) :=
  ⟨map_dvd f h.1,map_dvd f h.2⟩

theorem Same.norm [Algebra S R] (h : Same u v) :
    Same (Algebra.norm S u) (Algebra.norm S v) := h.map (Algebra.norm S)

theorem joint {ι : Type*} (s : Finset ι) (a b : ι → R)
    (h : ∀ l ∈ s, Same (a l) (b l)) : Same (∏ l ∈ s, a l) (∏ l ∈ s, b l) :=
  ⟨Finset.prod_dvd_prod_of_dvd _ _ fun l hl => (h l hl).1,
   Finset.prod_dvd_prod_of_dvd _ _ fun l hl => (h l hl).2⟩

private theorem restore (h : u ^ M = 1) (eq : k*i % M = 1) : (u ^ k) ^ i = u := by
  rw [← pow_mul,← Nat.mod_add_div (k*i) M,eq,pow_add,pow_mul,h,one_pow,mul_one,pow_one]

theorem power (a : u ^ M = 1) (b : v ^ M = 1) (h : k.Coprime M) :
    Same (u^k-v^k) (u-v) := by
  refine ⟨?_,sub_dvd_pow_sub_pow _ _ _⟩
  by_cases big : 1 < M
  · obtain ⟨r,_,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h big
    simpa only [restore a e,restore b e] using sub_dvd_pow_sub_pow (u^k) (v^k) r
  rcases (show M = 0 ∨ M = 1 by omega) with z|z
  · subst M
    simp [Nat.Coprime] at h
    simp [h]
  · subst M
    simp at a b
    simp [a,b]

theorem squares (a : u ^ M = 1) (b : v ^ M = 1) (h : Odd M) (L : ℕ) :
    Same (u^(2^L)-v^(2^L)) (u-v) := power a b ((Nat.coprime_two_left.mpr h).pow_left L)

/-- 较大的指数写在前面。指数差可以为零。 -/
theorem edge (hm : 0 < M) (hw : w^M = 1) (ord : j ≤ i)
    (e : (i-j).gcd M = d) : Same (w^i-w^j) (w^d-1) := by
  subst d
  let r := (i-j).gcd M
  have pos : 0 < r := Nat.gcd_pos_of_pos_right _ hm
  have h : (w^r)^(M/r) = 1 := by rw [← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),hw]
  have eq := power h (one_pow (M/r) : (1:R)^(M/r) = 1) (Nat.coprime_div_gcd_div_gcd pos)
  rw [one_pow,← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at eq
  have unit : IsUnit w := isUnit_of_dvd_unit (dvd_pow_self _ hm.ne') (hw.symm ▸ isUnit_one)
  rw [show w^i-w^j = (w^(i-j)-1)*w^j by rw [sub_mul,← pow_add,Nat.sub_add_cancel ord,one_mul]]
  refine ⟨dvd_trans ?_ eq.1,(unit.pow j).dvd_mul_right.mpr eq.2⟩
  obtain ⟨z,hz⟩ := (show w^j ∣ 1 from (unit.pow j).dvd)
  exact ⟨z,by rw [mul_assoc,← hz,mul_one]⟩

theorem conjugate (hw : w^M = 1) {σw : R} {n a b : ℕ} (sig : σw = w^n)
    (e : a + b*n ≡ i [MOD M]) : w^a * σw^b = w^i := by
  have red (j : ℕ) : w^j = w^(j%M) := by
    conv_lhs => rw [← Nat.mod_add_div j M]
    rw [pow_add,pow_mul,hw,one_pow,mul_one]
  rw [sig,← pow_mul,mul_comm n b,← pow_add,red (a+b*n),red i,e]

private theorem div_val {n : ℕ} [NeZero n] {x y : ZMod n} (h : x ∣ y) :
    Nat.gcd x.val n ∣ Nat.gcd y.val n := by
  obtain ⟨z,rfl⟩ := h
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
  rw [ZMod.val_mul]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

theorem Same.gcd {n : ℕ} [NeZero n] {x y : ZMod n} (h : Same x y) :
    Nat.gcd x.val n = Nat.gcd y.val n :=
  Nat.dvd_antisymm (div_val h.1) (div_val h.2)

end LucasIdeal

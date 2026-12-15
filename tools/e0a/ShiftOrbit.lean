import ShiftMixed
import ShiftFold
namespace BitRace.Shift

theorem frequencies {G : Type*} [CommGroup G] (w : G) (i j h : ℕ)
    (e : orderOf w=2^(i+h)) (v : 0 < j) :
    orderOf (w^(2^i))=2^h ∧ orderOf (w^(2^i)/w^(2^(i+j)))=2^h := by
  have t : orderOf (w^(2^i))=2^h := by
    rw [orderOf_pow' _ (by positivity),e,pow_add,Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨t,?_⟩
  let x := w^(2^i)
  have a : 2 ∣ 2^j := dvd_pow_self _ v.ne'
  have big : 1 < 2^j := Nat.one_lt_two_pow v.ne'
  have z : x/x^(2^j)=(x^(2^j-1))⁻¹ := by
    apply inv_injective
    rw [inv_inv,inv_div,div_eq_iff_eq_mul,←pow_succ,Nat.sub_add_cancel big.le]
  rw [pow_add 2 i j,pow_mul,z,orderOf_inv,orderOf_pow' _ (by omega),t]
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ 2^j-1 by omega)).pow_left h
  rw [c.gcd_eq_one,Nat.div_one]

theorem coeff {R : Type*} [CommRing R] (D z : R) (p a u : ℕ → R) (b : R) (r : ℕ)
    (pr : 1≤r)
    (base : ∀ i, 1 ≤ i → i ≤ r → p i=D^(2*i-1)*u i)
    (eq : D*u r+b+∑ i ∈ Finset.Ico 1 r, (a i*u (r-i)+z*u i*u (r-i))=0) :
    p r= -(D^(2*r-2)*b) - ∑ i ∈ Finset.Ico 1 r,
      (D^(2*i-1)*a i*p (r-i)+z*p i*p (r-i)) := by
  have sum : (∑ i ∈ Finset.Ico 1 r,
      (D^(2*i-1)*a i*p (r-i)+z*p i*p (r-i)))=
      D^(2*r-2)*∑ i ∈ Finset.Ico 1 r, (a i*u (r-i)+z*u i*u (r-i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨l,v⟩ := Finset.mem_Ico.mp hi
    rw [base i l v.le,base (r-i) (by omega) (by omega)]
    obtain ⟨s,t⟩ := convolution D (a i) (u (r-i)) (u i) r i l v
    linear_combination s+z*t
  rw [sum,base r pr le_rfl,show 2*r-1=2*r-2+1 by omega,pow_succ]
  linear_combination D^(2*r-2)*eq

end BitRace.Shift

import tools.e3.ProbeOrder
namespace BitRace.Joint
open Signed Finset
variable {R : Type} [CommRing R] {n q : ℕ}

/-- 同时保留偶项常数和奇项线性系数。 -/
theorem jet (x : R) (a : ℕ) :
    ∃ u v : R, D x (2*a)=(-1)^a*2+x^2*u ∧
      D x (2*a+1)=(-1)^a*(↑(2*a+1:ℕ):R)*x+x^2*v := by
  induction a with
  | zero => exact ⟨0,0,by norm_num [D],by norm_num [D]⟩
  | succ a ih =>
    obtain ⟨u,v,h,k⟩ := ih
    rw [Nat.mul_succ, D,D,D,k,h]
    push_cast
    rw [pow_succ (-1:R)]
    let z := (-1:R)^a*(2*a+1)+x*v-u
    exact ⟨z,x*z-v,by unfold z; ring,by unfold z; ring⟩

theorem derivative (a : ℕ) :
    (Polynomial.derivative (D (Polynomial.X : Polynomial ℤ) (2*a+1))).eval 0 =
      (-1)^a*(↑(2*a+1:ℕ):ℤ) := by
  obtain ⟨_,_,_,h⟩ := jet (Polynomial.X : Polynomial ℤ) a
  rw [h]
  simp [Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem simple {x : R} {r : ℕ} (odd : Odd r) (unit : IsUnit (r:R))
    (hit : D x r=0) : x^2 ∣ x := by
  obtain ⟨a,rfl⟩ := odd
  obtain ⟨_,v,_,e⟩ := jet x a
  have c := (isUnit_one.neg.pow a).mul unit
  apply c.dvd_mul_left.mp
  exact ⟨-v,by linear_combination hit-e⟩

theorem repeatDvd {x : R} (h : x^2 ∣ x) (e : ℕ) : x^e ∣ x := by
  induction e with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul ih (dvd_refl x)) (by rwa [← sq])

theorem primary {e : ℕ} (dvd : q^e ∣ n) (x : ℕ)
    (h : (x:ZMod n)^2 ∣ (x:ZMod n)) (d : q ∣ x) : q^e ∣ x := by
  obtain ⟨a,ha⟩ := repeatDvd h e
  have z := congrArg (ZMod.castHom dvd (ZMod (q^e))) ha
  rw [map_natCast,map_mul,map_pow,map_natCast,← Nat.cast_pow,
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd d e),zero_mul] at z
  exact (ZMod.natCast_eq_zero_iff _ _).mp z

theorem joint {S : Finset ℕ} {U : ℕ → ZMod n}
    (h : ∀ i ∈ S, U i ^ 2 ∣ U i) :
    (∏ i ∈ S, U i)^2 ∣ ∏ i ∈ S, U i := by
  rw [← prod_pow]
  exact prod_dvd_prod_of_dvd _ _ h

theorem select [NeZero n] {S : Finset ℕ} {U : ℕ → ZMod n}
    (h : ∀ i ∈ S, U i ^ 2 ∣ U i) (nz : ∏ i ∈ S, U i ≠ 0) :
    ∃ q, ∃ d : q ∣ n, q.Prime ∧ ∀ i ∈ S, ZMod.castHom d (ZMod q) (U i) ≠ 0 := by
  let v := ∏ i ∈ S, U i
  have ne : addOrderOf v ≠ 1 := by
    intro e
    exact nz (by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf v ∣ 1 by rw [e])))
  obtain ⟨q,p,a⟩ := Nat.exists_prime_and_dvd ne
  have d : q ∣ n := a.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  refine ⟨q,d,p,?_⟩
  intro i hi zero
  obtain ⟨w,hw⟩ := h i hi
  obtain ⟨t,ht⟩ := dvd_prod_of_mem U hi
  have ann : (1-U i*w)*v=0 := by
    unfold v
    rw [ht]
    linear_combination t*hw
  let f := ZMod.castHom d (ZMod q)
  have z : f (1-U i*w)=0 := by
    rw [← ZMod.natCast_zmod_val (1-U i*w),map_natCast,ZMod.natCast_eq_zero_iff]
    exact a.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,ann]))
  let : Fact q.Prime := ⟨p⟩
  change f (U i)=0 at zero
  simp [zero] at z
end BitRace.Joint

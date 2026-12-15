import RaceSextBranch

/-! 小乘子的三次曲线及其在未知阶上的一次投影。 -/
namespace BitRace.Sext
variable {A R T Q U e z y k M E B v : ℤ}

def poly (A T Q U e M z : ℤ) : ℤ := Q*z^3-e*z^2+(Q*T+U-A*M)*z-M

theorem window (sum : z+y=R+A*k) (prd : z*y+k=T) (approximation : Q*R=A*U+e)
    (index : M=z*(U+Q*k)) :
    A*M-Q*T=Q*z^2-e*z-Q*k ∧ poly A T Q U e M z=0 := by
  have a : A*M-Q*T=Q*z^2-e*z-Q*k := by
    linear_combination A*index-z*approximation-Q*z*sum+Q*prd
  refine ⟨a,?_⟩
  unfold poly
  linear_combination -z*a-index

theorem project (curve : poly A T Q U e M z=0)
    (same : E ∣ z-B) (slope : E ∣ 1+A*B-v) :
    E ∣ Q*B^3-e*B^2+(Q*T+U)*B-v*M := by
  rw [show Q*B^3-e*B^2+(Q*T+U)*B-v*M =
      poly A T Q U e M z-(z-B)*(Q*(z^2+z*B+B^2)-e*(z+B)+Q*T+U-A*M)+(1+A*B-v)*M by
        unfold poly; ring,curve]
  exact dvd_add (dvd_sub (dvd_zero _) (dvd_mul_of_dvd_left same _)) (dvd_mul_of_dvd_left slope _)

theorem reduceSlope {P a j : ℤ} (sub : E ∣ P) (unit : IsCoprime E v)
    (rel : P ∣ R-v*a) : E ∣ R+v*j ↔ E ∣ a+j := by
  have h := dvd_trans sub rel
  constructor
  · intro hit
    apply unit.dvd_of_dvd_mul_left
    rw [show v*(a+j)=R+v*j-(R-v*a) by ring]
    exact dvd_sub hit h
  intro hit
  rw [show R+v*j=R-v*a+v*(a+j) by ring]
  exact dvd_add h (dvd_mul_of_dvd_right hit _)

theorem stable {S : Type*} [CommRing S] {w x : S} (hw : w^2 ∣ w) (hx : x^2 ∣ x) :
    (w*x)^2 ∣ w*x := by rw [mul_pow]; exact mul_dvd_mul hw hx

theorem extract {S : Type*} [CommRing S] {w : S} (hw : w^2 ∣ w) (nz : w ≠ 0) :
    ∃ I : Ideal S, I.IsMaximal ∧ w ∉ I := by
  obtain ⟨a,ha⟩ := hw
  have bad : ¬ IsUnit (1-w*a) := by
    intro h
    apply nz
    apply h.mul_left_cancel
    rw [mul_zero]
    linear_combination ha
  obtain ⟨I,hi,mem⟩ := exists_max_ideal_of_mem_nonunits bad
  refine ⟨I,hi,fun h => hi.ne_top ?_⟩
  apply Ideal.eq_top_of_isUnit_mem _ _ (isUnit_one)
  simpa using I.add_mem mem (I.mul_mem_right a h)

#print axioms window
#print axioms project
#print axioms reduceSlope
#print axioms extract
end BitRace.Sext

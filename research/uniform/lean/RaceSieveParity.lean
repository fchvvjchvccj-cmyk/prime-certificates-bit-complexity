import RaceSieveTrace

/-! 同源坐标决定局部方向。该结论需要验证种子和迹的关系。 -/
namespace BitRace.Sieve
variable {K : Type} [Field K] {p L C t : ℕ}

theorem rootPower {d r : K} (root : r^2=d) (eq : p=2*L*t+1)
    (half : d^(L*C)= -1) (odd : Odd C) (fermat : d^(2*L*t)=1) :
    r^p=(-1:K)^t*r := by
  have h : (d^(L*t))^2=1 := by rw [←pow_mul,show L*t*2=2*L*t by ring,fermat]
  have a : (d^(L*t))^C=d^(L*t) := by
    obtain ⟨j,hj⟩ := odd
    rw [hj,pow_succ,pow_mul,h,one_pow,one_mul]
  rw [eq,pow_succ,mul_assoc,pow_mul,root,←a,←pow_mul,
    show L*t*C=L*C*t by ring,pow_mul d (L*C),half]

theorem direction [Fact p.Prime] [CharP K p] {d r : K}
    (root : r^2=d) (eq : p=2*L*t+1) (half : d^(L*C)= -1)
    (odd : Odd C) (fermat : d^(2*L*t)=1) :
    let z := (1+r)/(1-r)
    (Even t → z^p=z) ∧ (Odd t → z^p=z⁻¹) := by
  dsimp
  rw [div_pow,add_pow_char,sub_pow_char,one_pow,rootPower root eq half odd fermat]
  constructor
  · intro e
    rw [e.neg_one_pow,one_mul]
  intro o
  rw [o.neg_one_pow,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg,inv_div]

theorem traceLink {r : K} (a : 1-r≠0) (b : 1+r≠0) :
    (1+r)/(1-r)+((1+r)/(1-r))⁻¹=2*(1+r^2)/(1-r^2) := by
  have h : 1-r^2≠0 := by rw [show 1-r^2=(1-r)*(1+r) by ring];exact mul_ne_zero a b
  rw [inv_div]
  field_simp
  ring

#print axioms direction
#print axioms traceLink
end BitRace.Sieve

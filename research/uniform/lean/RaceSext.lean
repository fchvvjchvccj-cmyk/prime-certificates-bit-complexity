import RaceSieveTrace

/-! 任意次数的带符号定向和共享顶层的两个投影。负指数只用于群。 -/
namespace BitRace.Sext
variable {G : Type*} [CommGroup G] {m L t c a k N : ℤ}

theorem bind (r d : G) (root : r^m=d) (loc : d^(m*L*t)=1)
    (residue : c*a=t+m*k) (cop : IsCoprime c m) (period : d^(m*L*c)=1) :
    r^(1+m*L*t)=(d^(L*c))^a*r := by
  have hp : (d^(L*c))^a=d^(L*t) := by
    obtain ⟨u,v,hu⟩ := cop
    have hk : k=c*(u*k+v*a)-v*t := by
      linear_combination -k*hu - v*residue
    rw [←zpow_mul,show L*c*a=L*t+m*L*c*(u*k+v*a)+m*L*t*(-v) by
      linear_combination L*residue + m*L*hk,
      zpow_add,zpow_add,zpow_mul d (m*L*c),zpow_mul d (m*L*t),
      period,loc,one_zpow,one_zpow,mul_one,mul_one]
  rw [hp,zpow_add,zpow_one,show m*L*t=m*(L*t) by ring,zpow_mul,root,mul_comm]

theorem carrier (g : G) (top : g^(N^6)=g) (P : ℤ) (hp : 3*P=N^2+N+1) :
    ((g*g^(N^3)/(g^N*g^(N^4)))^(3:ℤ))^P=1 ∧
    (g*g^N/(g^(N^3)*g^(N^4)))^(N^2-N+1)=1 := by
  have eq : g^(1-N^6)=1 := by rw [zpow_sub,zpow_one,top,mul_inv_cancel]
  have rep (u v w : ℤ) : (g*g^u/(g^v*g^w))=g^(1+u-(v+w)) := by
    rw [zpow_sub,zpow_add,zpow_add,zpow_one,div_eq_mul_inv]
  constructor
  · rw [←zpow_mul,hp,rep,←zpow_mul,show (1+N^3-(N+N^4))*(N^2+N+1)=1-N^6 by ring,eq]
  · rw [rep,←zpow_mul,show (1+N-(N^3+N^4))*(N^2-N+1)=1-N^6 by ring,eq]

#print axioms bind
#print axioms carrier
end BitRace.Sext

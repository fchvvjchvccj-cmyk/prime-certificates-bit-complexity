import tools.e3.SignedEnd
namespace BitRace.Signed

variable {N C z t k r s E F G l : ℤ}

/-- 两端的符号由整数乘积决定，互补方向无需另作假设。 -/
theorem complement (prod : F*G=N) (main : N=1+z*C)
    (dv : E ∣ C) (first : F=1+z*E*r) :
    ∃ s : ℤ, G=1+z*E*s := by
  obtain ⟨a,ha⟩ := dv
  rw [first,main,ha] at prod
  exact ⟨a-r*G,by linear_combination prod⟩

theorem carry (nz : z≠0) (prod : (1+z*E*r)*(1+z*E*s)=1+z*C)
    (aux : C=1+z*t) (sub : E=1+z*k) :
    C=E*(r+s)+z*E^2*r*s ∧ ∃ l : ℤ, r+s=1+z*l ∧ t=k+E*l+E^2*r*s := by
  have a : C=E*(r+s)+z*E^2*r*s := by
    apply mul_left_cancel₀ nz
    linear_combination -prod
  refine ⟨a,t-k*(r+s)-E^2*r*s,?_,?_⟩
  · linear_combination aux-a-(r+s)*sub
  apply mul_left_cancel₀ nz
  have hl : r+s=1+z*(t-k*(r+s)-E^2*r*s) := by linear_combination aux-a-(r+s)*sub
  linear_combination a-aux+E*hl+sub

theorem cancel (sum : r+s=1+z*l) (eq : t=k+E*l+E^2*r*s) (zero : l=0) :
    E^2 ∣ k-t ∧ r^2-r+(t-k)/(E^2)=0 ∨ E=0 := by
  by_cases ne : E=0
  · exact Or.inr ne
  subst l
  simp only [mul_zero,add_zero] at sum eq
  left
  refine ⟨⟨-(r*s),by rw [eq]; ring⟩,?_⟩
  rw [eq,add_sub_cancel_left, mul_assoc (E^2),Int.mul_ediv_cancel_left _ (pow_ne_zero _ ne)]
  linear_combination r*sum

theorem rebuild (dv : E^2 ∣ k-t) (root : r^2-r+(t-k)/(E^2)=0)
    (sub : E=1+z*k) (aux : C=1+z*t) :
    (1+z*E*r)*(1+z*E*(1-r))=1+z*C := by
  have a := Int.ediv_mul_cancel (dvd_sub_comm.mp dv)
  linear_combination z^2*a-z^2*E^2*root+z*sub-z*aux

def Pattern (N z C t : ℤ) : Prop :=
  ∃ k r s l : ℤ, k≠0 ∧ r≠0 ∧ s≠0 ∧ |r|≤|s| ∧ (1+z*k) ∣ C ∧
    N=(1+z*(1+z*k)*r)*(1+z*(1+z*k)*s) ∧
    r+s=1+z*l ∧ t=k+(1+z*k)*l+(1+z*k)^2*r*s

theorem normalize {n M P e q : ℕ} {a b : ℤ}
    (sa : a*a=1) (sb : b*b=1) (pos : 0<P) (main : (n:ℤ)=P*M+a)
    (aux : b*M=1+a*b*P*t) (big : 1<q) (dv : q ∣ n) (lt : q<n)
    (eb : 1<e) (em : e ∣ M) (ed : Side P e) (qd : Side (P*e) q) :
    Pattern (a*n) (a*b*P) (b*M) t := by
  obtain ⟨d,u,sd,eu⟩ := ed
  obtain ⟨f,v,sf,qv⟩ := qd
  obtain ⟨g,hg⟩ := dv
  obtain ⟨m,hm⟩ := em
  let z : ℤ := a*b*P
  let k := a*b*u
  let r := a*b*d*v
  let G := a*f*g
  have z2 : a*b*(a*b)=1 := by linear_combination b^2*sa+sb
  have nz : z≠0 := mul_ne_zero (left_ne_zero_of_mul_eq_one z2) (by omega)
  have sub : d*e=1+z*k := by
    unfold z k
    linear_combination eu-P*u*z2
  have first : f*q=1+z*(d*e)*r := by
    push_cast at qv
    unfold z r
    linear_combination qv-P*e*v*(d^2*z2+sd)
  have ac : a*n=1+z*(b*M) := by
    unfold z
    linear_combination a*main+sa-a*P*M*sb
  have pr : f*q*G=a*n := by
    rw [hg,Nat.cast_mul]
    unfold G
    linear_combination a*q*g*sf
  have dc : d*(e:ℤ) ∣ b*M := by
    rw [hm,Nat.cast_mul]
    exact ⟨d*b*m,by linear_combination -b*m*e*sd⟩
  obtain ⟨s,hs⟩ := complement pr ac dc first
  have kn : k≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at sub
    have : (e:ℤ)*(e:ℤ)=1 := by linear_combination (d*e+1)*sub-(e:ℤ)^2*sd
    nlinarith [(show (1:ℤ)<e by omega)]
  have rn : r≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at first
    have : (q:ℤ)*(q:ℤ)=1 := by linear_combination (f*q+1)*first-(q:ℤ)^2*sf
    nlinarith [(show (1:ℤ)<q by omega)]
  have sn : s≠0 := by
    intro h
    rw [h,mul_zero,add_zero] at hs
    rw [hs,mul_one] at pr
    have : (q:ℤ)^2=(n:ℤ)^2 := by
      linear_combination (f*q+a*n)*pr-(q:ℤ)^2*sf+(n:ℤ)^2*sa
    nlinarith [(show (q:ℤ)<n by omega)]
  rw [first,hs] at pr
  obtain ⟨_,l,hl,eq⟩ := carry nz (pr.trans ac) aux sub
  rw [sub] at pr dc eq
  rcases le_total |r| |s| with h|h
  · exact ⟨k,r,s,l,kn,rn,sn,h,dc,pr.symm,hl,eq⟩
  exact ⟨k,s,r,l,kn,sn,rn,h,dc,by rw [pr.symm,mul_comm],by rw [add_comm,hl],
    by rw [eq]; ring⟩

theorem square (B u v a b : ℤ) :
    4*u*v*((a+B*u)*(b+B*v))+(a*v-b*u)^2=(2*u*v*B+a*v+b*u)^2 := by ring

theorem weight (a b f A u i v j B c m : ℤ) :
    a*f+b*A-u*i-v*j-B*max (a-m) 0-c*max (b-i) 0 =
    (a*f+b*A)-(u*i+v*j+B*max (a-m) 0+c*max (b-i) 0) := by ring
end BitRace.Signed

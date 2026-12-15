import RaceRadixStep

/-! 有限进位，允许输入有二次项 C。正负两端分别截断。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
variable {A B C M u w t : ℤ}

structure Cuts (M A B C L K U W T : ℤ) : Prop where
  mp : 3<M
  ap : 1≤A
  bp : 1≤B
  cp : 0≤C
  small : C≤B
  lp : 1≤L
  kp : 1≤K
  low : A≤(U+1)*L
  tiny : U*(B+3*U)+A<M
  pos : B<M*K
  upper : 3*(A*M+C)+B<(T+1)*(M-3)
  width : 3*(A*M+C+K)<(W+1)*(M*K-B)
  safe : W*(W+B)+3*(T+C)<M

variable {L K U W T : ℤ}

theorem negative (cut : Cuts M A B C L K U W T)
    (pos : 1≤u) (ht : L≤t) (h : u*w+t=A*M+C) (e : w=B+3*u+M*t) : False := by
  obtain ⟨mp,ap,bp,cp,small,lp,kp,low,tiny,_⟩ := cut
  have id : M*(A-u*t)=u*(B+3*u)+t-C := by
    linear_combination -h + u*e
  have r : u*t<A := by
    by_contra! f
    nlinarith only [id,mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤M)
      (by omega : A-u*t≤0),show B≤u*(B+3*u) by nlinarith,lp,ht,small]
  have l : u≤U := by
    by_contra! f
    nlinarith only [r,low,mul_le_mul (by omega : U+1≤u) ht (by omega) (by omega)]
  have k : t<A := by nlinarith
  have z : u*t+1≤A := by omega
  nlinarith only [tiny,id,mul_le_mul_of_nonneg_right z (by omega : 0≤M),
    mul_le_mul l (show B+3*u≤B+3*U by omega) (by omega) (by omega),k,cp]

theorem positive (cut : Cuts M A B C L K U W T)
    (nc : ∀ y : ℤ, y^2*(y-B)-3*C*y≠9*A)
    (pos : 1≤w) (hu : 1≤u) (ht : K≤t) (h : u*w=A*M+C+t) (e : w+M*t=B+3*u) : False := by
  obtain ⟨mp,ap,bp,cp,small,lp,kp,low,tiny,pk,upper,width,safe⟩ := cut
  have r : t≤T := by
    by_contra! f
    nlinarith only [h,e,pos,upper,mul_le_mul_of_nonneg_right (by omega : T+1≤t)
      (by omega : 0≤M-3),show u≤u*w by nlinarith]
  have id : (w*t-3*A)*M=w*(B-w)+3*(t+C) := by
    linear_combination w*e + 3*h
  have k : w≤W := by
    by_contra! f
    nlinarith only [id,width,sq_nonneg w,
      mul_le_mul_of_nonneg_right (by omega : W+1≤w) (by omega : 0≤M*K-B),
      mul_le_mul_of_nonneg_right ht (show 0≤M*w-3 by nlinarith)]
  have z : w*t=3*A := by
    have wb := mul_le_mul_of_nonneg_right k (by omega : 0≤B)
    have ws := pow_le_pow_left₀ (by omega : 0≤w) k 2
    rcases lt_trichotomy (w*t) (3*A) with l'|m'|h'
    · have g := mul_le_mul_of_nonneg_right (by omega : w*t-3*A≤ -1) (by omega : 0≤M)
      nlinarith only [id,safe,g,ws,ht,kp,cp,r,show 0≤w*B by nlinarith,wb]
    · exact m'
    · have g := mul_le_mul_of_nonneg_right (by omega : 1≤w*t-3*A) (by omega : 0≤M)
      nlinarith only [id,safe,g,wb,r,sq_nonneg w,sq_nonneg W]
  rw [z,sub_self,zero_mul] at id
  apply nc w
  linear_combination w*id + 3*z

def delta (M A B C t : ℤ) := (B-M*t)^2+12*(A*M+C+t)

theorem middle (cut : Cuts M A B C L K U W T)
    (nc : ∀ y : ℤ, y^2*(y-B)-3*C*y≠9*A)
    (pos : 1≤u) (hw : 1≤w) (h : (1+M*u)*w=A*M^2+C*M+B+3*u) :
    ∃ t x : ℤ, -L<t ∧ t<K ∧ x^2=delta M A B C t := by
  let t := u*w-(A*M+C)
  have e : w+M*t=B+3*u := by unfold t;linear_combination h
  have et : u*w=A*M+C+t := by unfold t;ring
  have l : -L<t := by
    by_contra! f
    apply negative (w:=w) (t:= -t) cut pos (by omega) (by omega)
    linear_combination e
  have k : t<K := by
    by_contra! f
    exact positive cut nc hw pos f et e
  refine ⟨t,6*u+B-M*t,l,k,?_⟩
  unfold delta
  linear_combination 12*et - 12*u*e

end BitRace.OrbitEnd.Joint.SumGate.Radix

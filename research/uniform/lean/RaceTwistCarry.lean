import RaceTwistFactors

/-! 对稀疏三次输入，互补因子产生一个整数进位。排除两个方向的非零进位后，
    只剩一条二次方程，不必取得格短向量。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist

variable {A B M u w t : ℤ}

private theorem low (a : 1≤A) (b : 1≤B) (big : 40*A^2+10*A*B<M)
    (pos : 1≤u) (ht : 1≤t) (h : u*w+t=A*M) (e : w=B+3*u+M*t) : False := by
  have bm : 10*B+40*A<M := by nlinarith [show A≤A^2 by nlinarith]
  have r : u*t<A := by
    by_contra! f
    nlinarith only [h,congrArg (u*·) e,mul_le_mul_of_nonneg_right f (by omega : 0≤M),
      ht,mul_nonneg (by omega : 0≤u) (by omega : 0≤B+3*u)]
  have l : u<A := by nlinarith
  have k : t<A := by nlinarith
  have z : u*t+1≤A := by omega
  nlinarith only [big,h,congrArg (u*·) e,mul_le_mul_of_nonneg_right z (by omega : 0≤M),
    mul_le_mul l.le (show B+3*u≤B+3*A by omega) (by omega) (by omega),
    k,show A≤A*B by nlinarith,show 0≤A*B by nlinarith,sq_nonneg A]

private theorem high (a : 1≤A) (b : 1≤B) (big : 40*A^2+10*A*B<M)
    (nc : ∀ y : ℤ, y^2*(y-B)≠9*A) (pos : 1≤w) (hu : 1≤u) (ht : 1≤t) (h : u*w=A*M+t) (e : w+M*t=B+3*u) : False := by
  have bm : 10*B+40*A<M := by nlinarith [show A≤A^2 by nlinarith]
  have r : t<4*A := by
    by_contra! f
    nlinarith only [h,e,pos,mul_le_mul_of_nonneg_right f (by omega : 0≤M-3),
      show u≤u*w by nlinarith,show M≤A*M by nlinarith,b,bm,a]
  have l : M<4*u := by nlinarith
  have k : w<5*A := by
    by_contra! f
    nlinarith only [h,r,mul_le_mul_of_nonneg_right f (show 0≤u by omega),
      mul_le_mul_of_nonneg_left l.le (show 0≤5*A by omega),bm,b,a,show M≤A*M by nlinarith]
  have id : (w*t-3*A)*M=w*(B-w)+3*t := by
    linear_combination w*e + 3*h
  have z : w*t=3*A := by
    have wb := mul_le_mul_of_nonneg_right k.le (by omega : 0≤B)
    have ws := pow_le_pow_left₀ (by omega : 0≤w) k.le 2
    have am : A≤A^2 := by nlinarith
    rcases lt_trichotomy (w*t) (3*A) with l'|m'|h'
    · have g := mul_le_mul_of_nonneg_right (by omega : w*t-3*A≤ -1) (by omega : 0≤M)
      nlinarith only [id,big,g,ws,ht,show 0≤w*B by nlinarith,show 0≤A*B by nlinarith,sq_nonneg A]
    · exact m'
    · have g := mul_le_mul_of_nonneg_right (by omega : 1≤w*t-3*A) (by omega : 0≤M)
      nlinarith only [id,big,g,wb,r,sq_nonneg w,am,a,show 0≤A*B by nlinarith]
  rw [z,sub_self,zero_mul] at id
  apply nc w
  linear_combination w*id + 3*z

theorem collapse (a : 1≤A) (b : 1≤B) (big : 40*A^2+10*A*B<M)
    (nc : ∀ y : ℤ, y^2*(y-B)≠9*A) (pos : 1≤u) (hw : 1≤w) (h : (1+M*u)*w=A*M^2+B+3*u) :
    (6*u+B)^2=B^2+12*A*M := by
  have e : w+M*(u*w-A*M)=B+3*u := by linear_combination h
  rcases lt_trichotomy (u*w) (A*M) with lo|mid|hi
  · exact (low (w:=w) a b big pos (t:=A*M-u*w) (by omega) (by ring) (by linear_combination e)).elim
  · rw [mid,sub_self,mul_zero,add_zero] at e
    linear_combination 12*mid - 12*u*e
  · exact (high a b big nc hw pos (t:=u*w-A*M) (by omega) (by ring) e).elim

theorem exclude {N : ℤ} (a : 1≤A) (b : 1≤B) (big : 40*A^2+10*A*B<M)
    (nc : ∀ y : ℤ, y^2*(y-B)≠9*A) (form : 3*N=A*M^3+B*M-3) (pos : 1≤u) (div : 1+M*u ∣ N)
    (ns : ∀ x : ℤ, x^2≠B^2+12*A*M) : False := by
  have co : IsCoprime (1+M*u) M := ⟨1,-u,by ring⟩
  have d : 1+M*u ∣ A*M^2+B+3*u := by
    apply co.dvd_of_dvd_mul_left
    rw [show M*(A*M^2+B+3*u)=3*N+(1+M*u)*3 by linear_combination -form]
    exact dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_right ..)
  obtain ⟨w,hw⟩ := d
  have mp : 0<M := by nlinarith
  have wp : 1≤w := by
    by_contra! f
    nlinarith only [hw,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤1+M*u)
      (by omega : w≤0),show 0≤A*M^2 by positivity,b,pos,a]
  exact ns _ (collapse a b big nc pos wp hw.symm)

end BitRace.OrbitEnd.Joint.SumGate.Twist

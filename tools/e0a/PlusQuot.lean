import PlusPacket
namespace BitRace.Plus

theorem pair (J D C R k u : ℤ) (hit : u^2+(R+k*J)*u+k=D*J+C) :
    let t := D-k*u
    D-C*u+R*u^2+u^3=(1+u*J)*t ∧
    J*t=u^2+R*u+k-C ∧
    J*k^2*t=(D-t)^2+R*k*(D-t)+k^2*(k-C) := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · linear_combination u*hit
  · linear_combination -hit
  · linear_combination -k^2*hit

theorem both (J D C R k a b : ℤ) (e : b-a=R+k*J) (v : a*b=D*J+C-k) :
    (D-k*a)+(D+k*b)=2*D+k*R+k^2*J ∧
    (D-k*a)*(D+k*b)=D^2+k*R*D+k^2*(k-C) := by
  constructor
  · linear_combination k*e
  · linear_combination k*D*e-k^2*v

theorem cancel (A w : ℤ) :
    (12*w+8*A-4)*(2-4*A*w)+48*A*(w^2+w+1)=
      (24+64*A-32*A^2)*w+64*A-8 := by ring

theorem middle (A J B C R k t : ℤ)
    (e : J*k^2*t=(A*J+B-t)^2+R*k*(A*J+B-t)+k^2*(k-C)) :
    let m := (k^2+2*A)*t-A^2*J-2*A*B-A*R*k+48*A*k
    J*m=(B-t)^2+k*(R*B+48*A*J)-R*k*t+k^2*(k-C) := by
  dsimp
  linear_combination e

theorem seven (D J C R k t T V : ℤ)
    (e : J*k^2*t=(D-t)^2+R*k*(D-t)+k^2*(k-C)) (h : T*t=V) :
    (D*T-V)^2+R*k*(D*T-V)*T+k^2*(k-C)*T^2-J*k^2*V*T=0 := by
  rw [←h]
  linear_combination -T^2*e

theorem short {u v k J R s : ℤ} (b : 1000000≤ s) (d : v-u=R+k*J)
    (prod : |u*v|≤23*s^4) (small : |u|≤ |v|) (r : |R|≤13*s)
    (j : 99*s^2≤100*J) (ne : k≠0) : |k| * |u|≤48*s^2 := by
  have l : 1≤|k| := by have := abs_pos.mpr ne; omega
  have y : |k| * J≤2*|v|+13*s := by
    rw [←abs_of_nonneg (show 0≤J by nlinarith),←abs_mul,show k*J=v-u-R by omega]
    linarith [abs_sub (v-u) R,abs_sub v u]
  rw [abs_mul] at prod
  have pos : 0<s^2 := by positivity
  have w : 98*s^2*|k|≤200*|v| := by
    nlinarith [mul_le_mul_of_nonneg_right j (abs_nonneg k),
      mul_le_mul_of_nonneg_left l pos.le]
  by_contra! bad
  linarith [mul_le_mul_of_nonneg_right w (abs_nonneg u),
    mul_lt_mul_of_pos_left bad pos,show 0≤ s^4 by positivity]

end BitRace.Plus

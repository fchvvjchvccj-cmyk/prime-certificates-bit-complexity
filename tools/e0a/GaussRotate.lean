import GaussStable

/-! 四阶根旋转。所有迹都先在域里解释，外验不信任输入根的来源。 -/
namespace BitRace.GaussGate
open BitRace.Hidden BitRace.TwinTrace BitRace.Recover

variable {L : Type*} [Field L]

theorem rotate {i x v : L} (ii : i^2 = -1) (u : x*v=1)
    {r k : ℕ} (ro : Odd r) (top : x^(2*k*r)=1) :
    D (i*x^k + (-i)*v^k) r = 0 ∧ (i*x^k + (-i)*v^k ≠ 0 ↔ x^(2*k)≠1) := by
  have pair : i*x^k * ((-i)*v^k)=1 := by
    have p : x^k*v^k=1 := by rw [← mul_pow,u,one_pow]
    linear_combination -(x^k*v^k)*ii+p
  have eq : (i*x^k)^2 = -x^(2*k) := by
    rw [mul_pow,ii,← pow_mul,mul_comm k]
    ring
  constructor
  · rw [zeroTrace pair,pow_mul,eq,ro.neg_pow,←pow_mul,top]
  · change (D (i*x^k + (-i)*v^k) 1 ≠ 0 ↔ _)
    rw [ne_eq,zeroTrace pair,show 2*1=2 by decide,eq,neg_inj]

theorem adjacent {a b i x v : L} (u : x*v=1)
    (left : (a^2+b^2)*x=a^2-b^2+2*a*b*i)
    (right : (a^2+b^2)*v=a^2-b^2-2*a*b*i) (k : ℕ) :
    (a^2+b^2)*D (x+v) (k+1)-(a^2-b^2)*D (x+v) k =
    2*a*b*(i*x^k+(-i)*v^k) := by
  rw [traceD u,traceD u,pow_succ,pow_succ]
  linear_combination x^k*left+v^k*right

theorem squareLink {n r : ℕ} [NeZero n] (ro : Odd r) (a : ZMod n)
    (eq : D a r=0) : D (2-a^2) r=2 := by
  have minus (j : ℕ) (x : ZMod n) : D (-x) j=(-1)^j*D x j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more j h k => rw [D,D,h,k,pow_succ,pow_succ];ring
  have e := (congruences a 2 r 1 (by decide)).2.1
  have y := (congruences a r 2 1 (by decide)).2.1
  rw [mul_comm 2 r,←y,eq,show D (0:ZMod n) 2= -2 by simp [D]] at e
  rw [show 2-a^2= -(D a 2) by simp [D];ring,minus,ro.neg_one_pow,e]
  ring

theorem zeroGate {n r H : ℕ} (rp : r.Prime) (ro : r%2=1)
    (hh : 1≤H) (bound : Window r H) (shape : n+1=2*H*r*(4*r-3))
    (x : ZMod n) (ne : x≠0) (hit : D x r=0) : n.Prime := by
  have pos : 0<n := by
    have : 2 ∣ n+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    omega
  have : NeZero n := ⟨pos.ne'⟩
  have o : Odd r := Nat.odd_iff.mpr ro
  have nz : x^2≠0 := by
    intro nil
    have kill (j : ℕ) : D x (2*j+1)=(-1)^j*(2*j+1:ℕ)*x ∧ D x (2*j)=(-1)^j*2 := by
      induction j with
      | zero => simp [D]
      | succ j ih =>
        rw [show 2*(j+1)=2*j+2 by omega,D,D,ih.1,ih.2,pow_succ]
        push_cast
        constructor
        · linear_combination (-1:ZMod n)^j*(2*j+1)*x*nil
        · linear_combination (-1:ZMod n)^j*(2*j+1)*nil
    obtain ⟨j,hj⟩ := o
    rw [hj,(kill j).1,← hj,mul_assoc] at hit
    have h := (isUnit_one.neg.pow j).mul_left_cancel (hit.trans (mul_zero _).symm)
    have z : (r:ZMod n) ∣ 1 := by
      refine ⟨((2*H:ℕ):ZMod n)*((4*r-3:ℕ):ZMod n),?_⟩
      have t := congrArg (fun m : ℕ => (m:ZMod n)) shape
      simp only [Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one,Nat.cast_mul] at t
      rw [t,Nat.cast_mul]
      ring
    obtain ⟨y,hy⟩ := z
    apply ne
    linear_combination y*h+x*hy
  apply sound rp ro hh bound shape (2-x^2) _ (squareLink o x hit)
  intro e
  exact nz (by linear_combination -e)

end BitRace.GaussGate

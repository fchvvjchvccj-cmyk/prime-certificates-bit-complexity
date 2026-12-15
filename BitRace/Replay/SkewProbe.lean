import BitRace.Replay.EndSign

/-! 不等长两段。把可见因子中额外的一层 q 保留到最后，允许首段重数高于回验段。 -/

namespace BitRace.ShortOrder.Skew
open Replay.Composite PlusTrace.EuclidStrip.Single SquarePart.EndSign

variable {n q r d v a R T : ℕ}

structure Fits (n q r d v : ℕ) : Prop where
  prime : q.Prime
  pos : 1 < n
  eq : n-1 = q^r*q^d*v
  low : 0 < d
  order : d ≤ r
  small : v < q^r

def probe (n a R T v : ℕ) :=
  let x := (a : ZMod n)^(v*R)
  decide (x ≠ 1 ∧ x^T = 1)

theorem blocked (hq : 2 ≤ q) (hr : 0 < R) (ht : T ∣ R)
    (eq : n = R*T*v+1) (small : v < R) (hu : q*R ∣ n-1) :
    ¬ Visible n (q*R) := by
  intro h
  obtain ⟨u,he⟩ := hu
  obtain ⟨x,y,hx,hy,prod⟩ := split_visible (show n = q*R*u+1 by omega) h
  have val : T*v = R*(q^2*(x*y))+q*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    nlinarith only [eq,prod]
  have all : T ∣ R*(q^2*(x*y))+q*(x+y) := val ▸ dvd_mul_right T v
  have dv : T ∣ q*(x+y) := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left ht (q^2*(x*y)))).mpr all
  have s := Nat.le_of_dvd (show 0 < q*(x+y) by positivity) dv
  have m : x+y ≤ q*(x*y) := by
    have := Nat.mul_le_mul_right (x*y) hq
    nlinarith
  have le : T ≤ q^2*(x*y) := s.trans (by rw [sq,mul_assoc];exact Nat.mul_le_mul_left q m)
  have := Nat.mul_le_mul_left R le
  nlinarith only [this,val,show 0 < q*(x+y) by positivity,
    Nat.mul_le_mul_left T small.le]

theorem sound (h : Fits n q r d v) (hit : probe n a (q^r) (q^d) v = true) : n.Prime := by
  obtain ⟨hq,hn,eq,low,order,small⟩ := h
  cases d with
  | zero => omega
  | succ j =>
    obtain ⟨y,good⟩ := obtain_power (r:=r) (d:=j) (v:=v) (a:=a) hn hq hit
    have he : n=q^(r+1)*(q^j*v)+1 := by
      rw [pow_succ q j] at eq
      rw [pow_succ]
      rw [show q^r*q*(q^j*v)=q^r*(q^j*q)*v by ring,← eq];omega
    by_contra bad
    have vis := visible_power hq he good bad
    rw [pow_succ'] at he vis
    exact blocked hq.two_le (pow_pos hq.pos r) (pow_dvd_pow q order)
      (by omega : n=q^r*q^(j+1)*v+1) small ⟨q^j*v,by omega⟩ vis

theorem prime_iff (h : Fits n q r d v) (hp : n.Prime) (lo : 0<a) (lt : a<n) :
    probe n a (q^r) (q^d) v = true ↔ (a:ZMod n)^(v*q^r) ≠ 1 := by
  let : Fact n.Prime := ⟨hp⟩
  have nz : (a:ZMod n) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt lo lt
    ((ZMod.natCast_eq_zero_iff _ _).mp e)
  simp only [probe,decide_eq_true_eq,← pow_mul,show v*q^r*q^d=n-1 by rw [h.eq];ring,
    ZMod.pow_card_sub_one_eq_one nz,and_true]

/-- 实际首段只取半指数，回验沿用原六次单位根。 -/
def cube (n a R T v : ℕ) :=
  let y := (a:ZMod n)^(v/2*R)
  if sign y then false else decide (sixth (y^(T/3)))

theorem cube_eq (h : Fits n 3 r d v) (ho : Odd n) :
    cube n a (3^r) (3^d) v = probe n a (3^r) (3^d) v := by
  let y := (a:ZMod n)^(v/2*3^r)
  let z := y^(3^d/3)
  have odd : Odd (3:ℕ) := by decide
  have ev : Even v := by
    by_contra! hv
    have t := ((odd.pow (n:=r)).mul (odd.pow (n:=d))).mul hv
    rw [← h.eq] at t
    obtain ⟨i,hi⟩ := t
    obtain ⟨j,hj⟩ := ho
    omega
  have e : (a:ZMod n)^(v*3^r)=y^2 := by
    have eq : v*3^r=v/2*3^r*2 := by
      obtain ⟨i,hi⟩ := ev
      rw [show v/2=i by omega,hi];ring
    rw [eq,pow_mul]
  have f : y^(3^d)=z^3 := by
    unfold z
    rw [← pow_mul y _ 3,Nat.div_mul_cancel (dvd_pow_self _ h.low.ne')]
  have g : (y^2)^(3^d)=(z^3)^2 := by
    rw [← f,← pow_mul y 2 _,← pow_mul y (3^d) 2,mul_comm 2]
  have spec : probe n a (3^r) (3^d) v = true ↔ y^2 ≠ 1 ∧ (z^3)^2=1 := by
    simp only [probe,decide_eq_true_eq,e,g]
  apply Bool.eq_iff_iff.mpr
  change (if sign y then false else decide (sixth z)) = true ↔ _
  constructor
  · intro hit
    split at hit
    · contradiction
    next ne =>
      have t := (of_decide_eq_true hit).cube
      exact spec.mpr ⟨odd_sign odd.pow (f.symm ▸ t) ne,t.sq⟩
  · intro hit
    have hp := sound h hit
    obtain ⟨ne,sq⟩ := spec.mp hit
    rw [ite_eq_right (fun hy => ne hy.sq)]
    exact decide_eq_true (of_cube hp (sign_of_sq hp sq))

end BitRace.ShortOrder.Skew

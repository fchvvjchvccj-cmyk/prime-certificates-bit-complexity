import RaceIntervalRoot

/-! 已知 A，隐藏倍数 f≥H。精确中心时 V=AD+C，终检开较小的平方。 -/
namespace BitRace.Interval
variable {n A C H f t u D x y : ℕ}

def Band (n A C H : ℕ) : Prop :=
  ∀ d : ℕ, H^2≤d → H*C≤(A*H+1)*d+H^2 → (A*H-1)*d≤H*C+H^2 →
    4*d*n≤(A*d+C)^2 →
    ¬Square.hit n ((A*d+C)+Nat.sqrt ((A*d+C)^2-4*d*n))

theorem brackets {a b : ℕ} {s : ℤ} (sp : |s|≤1) (ha : H≤a) (hb : H≤b)
    (mul : D=a*b) (rel : (C:ℤ)=A*(D:ℤ)+b+s*a) :
    H^2≤D ∧ H*C≤(A*H+1)*D+H^2 ∧ (A*H-1)*D≤H*C+H^2 := by
  have h : H*(b+a)≤D+H^2 := by
    rw [mul];nlinarith [Nat.mul_le_mul ha hb]
  have z : H^2≤D := by rw [sq,mul];gcongr
  have l : -((b:ℤ)+a)≤(C:ℤ)-A*(D:ℤ) := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp sp).1 (Int.natCast_nonneg a),
      Int.natCast_nonneg b]
  have r : (C:ℤ)-A*(D:ℤ)≤b+a := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp sp).2 (Int.natCast_nonneg a)]
  have g := Int.ofNat_le.mpr h
  push_cast at g
  refine ⟨z,?_,?_⟩
  · apply Int.ofNat_le.mp;push_cast
    linarith [mul_le_mul_of_nonneg_left r (Int.natCast_nonneg H)]
  by_cases hz : 1≤A*H
  · apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hz]
    linarith [mul_le_mul_of_nonneg_left l (Int.natCast_nonneg H)]
  simp [Nat.sub_eq_zero_of_le (by omega : A*H≤1)]

set_option maxHeartbeats 1000000 in
theorem center {s : ℤ} (ap : 4≤A) (sp : |s|≤1)
    (sn : (n:ℤ)=s+A*(C:ℤ)) (p : 0<H) (hf : H≤f)
    (eq : n=x*y) (hx : 1<x) (hy : 1<y) (tp : 0<t) (up : 0<u)
    (ex : x=1+t*(A*f)) (ey : (y:ℤ)=s+u*((A*f:ℕ):ℤ)) (no : Band n A C H) :
    False := by
  let d := (f*t)*(f*u)
  have px : H≤f*t := by nlinarith
  have py : H≤f*u := by nlinarith
  have w : (x:ℤ)=1+t*((A*f:ℕ):ℤ) := by exact_mod_cast ex
  have g : (C:ℤ)=A*(d:ℤ)+(f*u:ℕ)+s*(f*t:ℕ) := by
    apply mul_left_cancel₀ (show (A:ℤ)≠0 by omega)
    rw [eq,Nat.cast_mul,w,ey] at sn
    unfold d;push_cast at *
    linear_combination -sn
  obtain ⟨a,b,c⟩ := brackets sp px py (show d=f*t*(f*u) from rfl) g
  have v : (A*d+C:ℕ)=f*(u*x+t*y) := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,g]
    unfold d;push_cast at *
    rw [w,ey];ring
  have dt : ((A*d+C:ℕ):ℤ)^2-4*d*n=((f:ℤ)*(u*x-(t:ℤ)*y))^2 := by
    rw [v,eq];unfold d;push_cast;ring
  have h : 4*d*n≤(A*d+C)^2 := by
    exact_mod_cast (sub_nonneg.mp (by rw [dt];exact sq_nonneg _) :
      (4:ℤ)*d*n≤((A*d+C:ℕ):ℤ)^2)
  apply no d a b c h
  have big : 2*f+1<A*f := by nlinarith
  have yb : 2*f*u<y := by
    apply Int.ofNat_lt.mp;push_cast
    push_cast at ey
    have h1 := Int.ofNat_le.mpr (Nat.mul_le_mul_right u big)
    push_cast at h1
    linarith [(abs_le.mp sp).1,show (1:ℤ)≤u by exact_mod_cast up]
  apply Square.recover hx hy eq (show 0<f by omega) tp up
    (by nlinarith only [Nat.mul_le_mul_right t big,ex,tp]) yb v
  rw [Nat.cast_sub h];push_cast at dt ⊢
  exact dt

end BitRace.Interval

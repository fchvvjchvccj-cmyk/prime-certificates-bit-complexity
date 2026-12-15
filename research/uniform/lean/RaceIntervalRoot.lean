import RaceSquareCore

/-! 区间证据只约束真正的合数分解。V 和 D 的枚举不需要知道 L。 -/
namespace BitRace.Interval
variable {n x y t u L F D V lo hi J : ℕ}

theorem frame (eq : n=x*y) (e : D=t*u*L^2)
    (lx : t*L*lo≤x) (ux : x≤t*L*hi) (ly : u*L*lo≤y) (uy : y≤u*L*hi) :
    D*lo^2≤n ∧ n≤D*hi^2 := by
  rw [e,eq]
  constructor
  · convert Nat.mul_le_mul lx ly using 1;ring
  · convert Nat.mul_le_mul ux uy using 1;ring

theorem near (_d : 0<D) (_l : 0<lo) (v : 2*D*lo≤V) (low : D*lo^2≤n)
    (a : 4*D*n≤V^2) (w : V^2≤4*D*n+4*D^2) (j : D≤J*lo) :
    Nat.sqrt (4*D*n)≤V ∧ V≤Nat.sqrt (4*D*n)+J := by
  let r := Nat.sqrt (4*D*n)
  have sl : r*r≤4*D*n := Nat.sqrt_le _
  have sr : 4*D*n<(r+1)*(r+1) := Nat.lt_succ_sqrt _
  have z : 4*D*D*lo^2≤4*D*n := by rw [mul_assoc (4*D)];gcongr
  have hl : 2*D*lo≤r := by nlinarith only [z,sr]
  have p : 4*D^2 ≤ J*(V+r) := calc
    _ ≤ 4*D*(J*lo) := by nlinarith
    _ = J*(2*D*lo+2*D*lo) := by ring
    _ ≤ _ := by gcongr
  change r≤V ∧ V≤r+J
  refine ⟨by nlinarith only [sl,a],?_⟩
  by_contra! h
  have m := Nat.mul_le_mul_right (V+r+1) (show r+1+J≤V by omega)
  nlinarith only [m,w,sr,p,show 0≤J by omega]

def Clear (n lo hi J : ℕ) : Prop :=
  ∀ D V : ℕ, 0<D → D*lo^2≤n → n≤D*hi^2 →
    Nat.sqrt (4*D*n)≤V → V≤Nat.sqrt (4*D*n)+J → 4*D*n≤V^2 →
    ¬Square.hit n (V+Nat.sqrt (V^2-4*D*n))

set_option maxHeartbeats 1500000 in
theorem finish {s : ℤ} (hx : 1<x) (hy : 1<y) (eq : n=x*y)
    (tp : 0<t) (up : 0<u) (lp : 0<L) (large : 2*L+1<F)
    (ex : x=1+t*F) (ey : (y:ℤ)=s+u*F) (sg : |s|≤1)
    (l : 0<lo) (left : L*lo+1≤F) (right : F+1≤L*hi)
    (cap : n≤J*lo^3) (clean : Clear n lo hi J) : False := by
  let d := t*u*L^2
  let v := L*(u*x+t*y)
  have dp : 0<d := by unfold d;positivity
  have lx : t*L*lo≤x := by nlinarith only [Nat.mul_le_mul_left t left,ex,show 0≤t by omega]
  have ux : x≤t*L*hi := by nlinarith only [Nat.mul_le_mul_left t right,ex,tp]
  have ly : u*L*lo≤y := by
    have e : (u:ℤ)*(L*lo+1)≤u*F := by exact_mod_cast Nat.mul_le_mul_left u left
    apply Int.ofNat_le.mp;push_cast;linarith [(abs_le.mp sg).1,show (1:ℤ)≤u by exact_mod_cast up]
  have uy : y≤u*L*hi := by
    have e : (u:ℤ)*(F+1)≤u*(L*hi) := by exact_mod_cast Nat.mul_le_mul_left u right
    apply Int.ofNat_le.mp;push_cast;linarith [(abs_le.mp sg).2,show (1:ℤ)≤u by exact_mod_cast up]
  obtain ⟨a,b⟩ := frame eq (show d=t*u*L^2 from rfl) lx ux ly uy
  have vl : 2*d*lo≤v := by
    unfold v d
    convert Nat.mul_le_mul_left L (Nat.add_le_add (Nat.mul_le_mul_left u lx)
      (Nat.mul_le_mul_left t ly)) using 1;ring
  have stronger : |(L:ℤ)*(u*x-(t:ℤ)*y)|≤2*d := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg L)]
    have e : |(u:ℤ)*x-t*y|≤2*((t*u:ℕ):ℤ) := by
      have f : (x:ℤ)=1+(t:ℤ)*F := by exact_mod_cast ex
      rw [show (u:ℤ)*x-t*y=u-t*s by rw [f,ey];ring]
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg t),abs_of_nonneg (Int.natCast_nonneg u)]
      linarith [mul_le_mul_of_nonneg_left sg (Int.natCast_nonneg t),
        show (t:ℤ)+u≤2*((t*u:ℕ):ℤ) by exact_mod_cast (by nlinarith : t+u≤2*(t*u))]
    apply (mul_le_mul_of_nonneg_left e (Int.natCast_nonneg L)).trans
    exact_mod_cast (show L*(2*(t*u))≤2*d by unfold d;nlinarith [Nat.mul_le_mul_left (2*t*u) (show L≤L^2 by nlinarith)])
  have delta : (v:ℤ)^2-4*d*n=((L:ℤ)*(u*x-(t:ℤ)*y))^2 := by
    unfold v d;rw [eq];push_cast;ring
  have low : 4*d*n≤v^2 := by exact_mod_cast (sub_nonneg.mp (by rw [delta];exact sq_nonneg _): (4:ℤ)*d*n≤(v:ℤ)^2)
  have high : v^2≤4*d*n+4*d^2 := by
    have g := pow_le_pow_left₀ (abs_nonneg _) stronger 2
    rw [sq_abs] at g
    apply Int.ofNat_le.mp;push_cast;linarith
  have j : d≤J*lo := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<lo^2 by positivity)
    exact a.trans (by convert cap using 1;ring)
  obtain ⟨p,q⟩ := near dp l vl a low high j
  apply clean d v dp a b p q low
  apply Square.recover hx hy eq lp tp up (by nlinarith only [Nat.mul_le_mul_right t large,ex,tp]) (by
    have g := Nat.mul_le_mul_right u large
    apply Int.ofNat_lt.mp;push_cast
    have j' : ((2*(L:ℤ)+1)+1)*u≤(F:ℤ)*u := by exact_mod_cast g
    linarith [(abs_le.mp sg).1,show (1:ℤ)≤u by exact_mod_cast up]) rfl
  push_cast [Nat.cast_sub low]
  exact delta

end BitRace.Interval

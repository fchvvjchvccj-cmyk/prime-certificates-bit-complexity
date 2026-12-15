import LucasSparseTrace

/-! 首项系数为一。两次递推回到原行列式，持续下降。 -/
namespace LucasSparseUnit
variable {A P x y t d u v : ℤ} {j : ℕ}

theorem squares (dv : (7:ℤ)^j ∣ x^2+y^2) : (7:ℤ)^j ∣ y^2 := by
  induction j using Nat.twoStepInduction generalizing x y with
  | zero => simp
  | one =>
    rw [pow_one] at *
    have z : (x:ZMod 7)^2+(y:ZMod 7)^2=0 := by
      rw [←Int.cast_pow,←Int.cast_pow,←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd];exact dv
    have r : ∀ a b : ZMod 7, a^2+b^2=0 → b=0 := by decide
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp (r _ _ z)
    exact dvd_pow e (by decide)
  | more i ih _ =>
    have h := (pow_dvd_pow (7:ℤ) (by omega : 1 ≤ i+2)).trans dv
    rw [pow_one] at h
    have z : (x:ZMod 7)^2+(y:ZMod 7)^2=0 := by
      rw [←Int.cast_pow,←Int.cast_pow,←Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd];exact h
    have r : ∀ a b : ZMod 7, a^2+b^2=0 → a=0 ∧ b=0 := by decide
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp (r _ _ z).1
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp (r _ _ z).2
    rw [ha,hb,mul_pow,mul_pow,←mul_add,pow_add,mul_comm (7^i)] at dv
    rw [hb,mul_pow,pow_add,mul_comm (7^i)]
    obtain ⟨k,hk⟩ := dv
    rw [mul_assoc] at hk
    exact mul_dvd_mul_left _ (ih (x:=a) ⟨k,mul_left_cancel₀ (by decide : (7:ℤ)^2≠0) hk⟩)

theorem step (eq : v^2+A*u*v-u^2=t) (big : 3* |t| * |v|≤ |u|)
    (a : 1≤ |v|) (b : 1≤ |t|) (c : 5* |t|≤ |A|) :
    |u-A*v|< |v| ∧ 3* |t| * |u-A*v|≤ |v| := by
  have e : |u| * |u-A*v|≤ |v|^2+ |t| := by
    rw [←abs_mul,show u*(u-A*v)=v^2-t by linear_combination -eq]
    rw [sq_abs]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg v)])
  have h : |u-A*v|< |v| := by
    by_contra! bad
    have f := mul_le_mul big bad (abs_nonneg _) (abs_nonneg _)
    nlinarith only [f,e,show 1≤ |v|^2 by nlinarith, b,
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (show 1≤ |v|^2 by nlinarith))]
  have r := abs_sub u (u-A*v)
  rw [sub_sub_cancel,abs_mul] at r
  refine ⟨h,?_⟩
  by_cases zero : u-A*v=0
  · rw [zero,abs_zero,mul_zero];exact abs_nonneg _
  have g : 1≤ |u-A*v| := by have := abs_pos.mpr zero;omega
  have f : 4* |t| * |v| ≤ |u| := by
    nlinarith [mul_le_mul_of_nonneg_right c (abs_nonneg v)]
  have j := mul_le_mul_of_nonneg_right f (abs_nonneg (u-A*v))
  have k := le_mul_of_one_le_right (abs_nonneg t) (one_le_mul_of_one_le_of_one_le a g)
  apply le_of_mul_le_mul_left _ (show 0< |v| by omega)
  nlinarith only [e,j,k]

theorem infinite {u v : ℤ} (eq : v^2+A*u*v-u^2=t) (big : 3* |t| * |v|≤ |u|)
    (b : 1≤ |t|) (c : 5* |t|≤ |A|) (nz : ¬ A ∣ u)
    (neg : ∀ w : ℤ, t ≠ -(w^2)) : False := by
  have hv : 1≤ |v| := by
    by_contra! bad
    rw [show v=0 from abs_eq_zero.mp (by have := abs_nonneg v;omega)] at eq
    exact neg u (by linarith)
  obtain ⟨_,b'⟩ := step eq big hv b c
  have nz' : ¬ A ∣ u-A*v := fun h => nz (by simpa using dvd_add h (dvd_mul_right A v))
  have z : 1≤ |u-A*v| := by
    by_contra! bad
    have s : u-A*v=0 := abs_eq_zero.mp (by have := abs_nonneg (u-A*v);omega)
    exact nz' (by rw [s];exact dvd_zero _)
  have e : (u-A*v)^2+A*v*(u-A*v)-v^2= -t := by linear_combination -eq
  obtain ⟨_,b''⟩ := step e (by rwa [abs_neg]) z (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [abs_neg] at b''
  apply infinite (u:=u-A*v) (v:=v-A*(u-A*v)) _ b'' b c nz' neg
  linear_combination eq
termination_by u.natAbs
decreasing_by
  have := (step eq big hv b c).1
  have mm := mul_le_mul_of_nonneg_right b (abs_nonneg v)
  have lt : |u-A*v|< |u| := by linarith
  rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs u] at lt
  omega
theorem start (hd : d=2*7^j) (hp : P≥343) (p7 : 7 ∣ P) (hx : 1≤ |x|)
    (ht : 1≤ |t|) (eq : x^2+d*(4*P*t-211)*x=d^2+t) (sg : |x| * |t|=x*t) : False := by
  have h : 0<d := by rw [hd];positivity
  have big : 3* |t| * |x|≤d := by
    have f : |t|≤d* |x| * |t| := le_mul_of_one_le_left (by positivity) (by nlinarith)
    apply le_of_mul_le_mul_left _ h
    nlinarith only [f,sq_nonneg x,eq,congrArg (fun z : ℤ => 4*d*P*z) sg,
      mul_le_mul_of_nonneg_left (le_abs_self x) (show 0≤d*211 by positivity),
      mul_le_mul_of_nonneg_left (show 300* |t|≤4*P* |t| by nlinarith)
        (show 0≤d* |x| by positivity),mul_le_mul_of_nonneg_left ht (show 0≤d* |x| by positivity),le_abs_self t]
  have c : 5* |t| ≤ |4*P*t-211| := by
    rcases le_total 0 t with a|a
    · apply le_trans _ (le_abs_self _)
      rw [abs_of_nonneg a] at ht ⊢;nlinarith
    apply le_trans _ (neg_le_abs _)
    rw [abs_of_nonpos a] at ht ⊢;nlinarith
  apply infinite (A:=4*P*t-211) (u:=d) (v:=x) (by linear_combination eq)
    (big.trans (le_abs_self d)) ht c
  · intro bad
    have dv : (4*P*t-211).natAbs ∣ 2*7^j := by
      rw [hd,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow] at bad
      exact bad
    have cp : Nat.Coprime (4*P*t-211).natAbs 7 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
      intro q
      have z : (7:ℤ) ∣ 4*P*t-211 := by rw [←Int.natAbs_dvd_natAbs];exact q
      have f : (7:ℤ) ∣ 211 := by
        simpa using dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right p7 4) t) z
      exact (by decide : ¬ (7:ℤ) ∣ 211) f
    have f := Nat.le_of_dvd (by decide : 0<2) ((cp.pow_right j).dvd_of_dvd_mul_right dv)
    rw [Int.abs_eq_natAbs (4*P*t-211)] at c
    omega
  · intro w hw
    have dv : (7:ℤ)^j ∣ x^2+w^2 := by
      refine ⟨2*(d-(4*P*t-211)*x),?_⟩
      rw [hw] at eq ⊢
      linear_combination eq+(d-(4*P*(-w^2)-211)*x)*hd
    have g := Int.le_of_dvd (show 0<w^2 by rw [hw,abs_neg,abs_of_nonneg (sq_nonneg w)] at ht;omega)
      (squares dv)
    rw [hw,abs_neg,abs_of_nonneg (sq_nonneg w)] at big
    nlinarith
open LucasSparseTrace
variable {n B j l k x y d : ℕ}

theorem reject (bnd : 3≤l) {a b : ℤ} (ha : 1≤a) (hb : 1≤b)
    (eq : let u : ℤ := 2*7^j
          let p : ℤ := 7^l
          u^2*(4*p*u)+211*u=(4*p*u)*(a*b)+b-a) : False := by
  let u : ℤ := 2*7^j
  let p : ℤ := 7^l
  let z := a*b-u^2
  have sub : a-b=u*(4*p*z-211) := by unfold z;dsimp only [u,p] at *;linear_combination eq
  have hp : 343≤p := pow_le_pow_right₀ (by decide : (1:ℤ)≤7) bnd
  have p7 : 7 ∣ p := dvd_pow_self _ (by omega : l≠0)
  have ht : 1≤ |z| := by
    by_contra! bad
    have he : z=0 := abs_eq_zero.mp (by have := abs_nonneg z;omega)
    rw [he] at sub
    have h : (a+b)^2=44525*u^2 := by
      unfold z at he
      linear_combination 4*he+(a-b-211*u)*sub
    obtain ⟨v,hv⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show u^2 ∣ (a+b)^2 by rw [h];exact dvd_mul_left ..)
    rw [hv,mul_pow,mul_comm (44525:ℤ)] at h
    have e := mul_left_cancel₀ (by unfold u;positivity : u^2≠0) h
    rcases le_or_gt |v| 211 with t|t
    · nlinarith [sq_abs v,abs_nonneg v]
    · have : 212≤ |v| := by omega
      nlinarith [sq_abs v]
  rcases le_or_gt 0 z with s|s
  · apply start (d:=u) rfl hp p7 (hb.trans (le_abs_self b)) ht
    · rw [←sub];unfold z;ring
    rw [abs_of_nonneg (by omega : 0≤b),abs_of_nonneg s]
  apply start (d:=u) rfl hp p7 (show 1≤ |-a| by rw [abs_neg];exact ha.trans (le_abs_self a)) ht
  · rw [←sub];unfold z;ring
  rw [abs_neg,abs_of_nonneg (by omega : 0≤a),abs_of_neg s];ring

theorem noPair (bnd : 3≤l) (dd : d=2*7^j) (bb : B=4*7^l*d)
    (shape : n+1=B*(d^2*B+211*d))
    (hx : 1<x) (xy : n=x*y) (dir : x ≡ 1 [MOD B]) : False := by
  obtain ⟨a,ea⟩ := (Nat.modEq_iff_dvd' hx.le).mp dir.symm
  have dy : B ∣ y+1 := by
    have s : B ∣ n+1 := ⟨_,shape⟩
    have r : B ∣ (x-1)*y := by rw [ea];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    convert Nat.dvd_sub s r using 1
    rw [Nat.sub_mul,one_mul,xy];have : y≤x*y := by nlinarith
    omega
  obtain ⟨b,eb⟩ := dy
  have ha : 0<a := by by_contra! z;rw [show a=0 by omega,mul_zero] at ea;omega
  have hb : 0<b := by by_contra! z;rw [show b=0 by omega,mul_zero] at eb;omega
  have hB : 0<B := by rw [bb,dd];positivity
  have e : d^2*B+211*d+a=B*(a*b)+b := by
    apply Nat.eq_of_mul_eq_mul_left hB
    rw [mul_add,←shape,xy,show x=B*a+1 by omega]
    nlinarith only [congrArg (fun z : ℕ => (B*a+1)*z) eb]
  rw [bb,dd] at e
  apply reject bnd (a:=a) (b:=b) (by omega) (by omega)
  dsimp only
  rw [eq_sub_iff_add_eq];exact_mod_cast e

theorem prime (bnd : 3≤l) (dd : d=2*7^j) (bb : B=4*7^l*d)
    (gt : 1<n) (shape : n+1=B*(d^2*B+211*d))
    {q : ℕ} (pr : q.Prime) (dv : q ∣ n) (sign : B ∣ q-1 ∨ B ∣ q+1) :
    n.Prime := by
  by_contra bad
  obtain ⟨v,hv⟩ := dv
  have hv' : 1<v := by
    by_contra! r
    interval_cases v
    · simp at hv;omega
    · simp at hv;exact bad (hv.symm ▸ pr)
  obtain ⟨x,hx,_,⟨y,eq⟩,dir⟩ := BitRace.Hidden.complementary hv pr.one_lt hv' ⟨_,shape⟩ sign
  exact noPair bnd dd bb shape hx eq dir
theorem sound (bnd : 3≤l) (rel : j+l=k+1) (gt : 1<n)
    (shape : n+1=(8*7^(k+1))*((2*7^j)^2*(8*7^(k+1))+211*(2*7^j)))
    (X : ZMod n) (eq : test k X=0) : n.Prime := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have d : 8*7^(k+1) ∣ n+1 := ⟨_,shape⟩
  have cp : n.Coprime (8*7^(k+1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have nt : q≠2 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_left (by decide) _
  have ns : q≠7 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  apply prime bnd rfl _ gt shape pr dv (localOrder pr dv nt ns X eq)
  rw [←rel,pow_add];ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem sample : Nat.Prime 22559945494969137967236488725725580255543538479 := by
  apply sound (j:=11) (l:=4) (k:=14) (by decide) (by decide) (by decide) (by decide)
    12702840722752688540734052471265542879339919269
  decide +kernel
end LucasSparseUnit

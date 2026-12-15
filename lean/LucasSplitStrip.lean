import LucasSplitGate

/-! 三部单独使用时的整数窗口。对每个符号只需要两个固定长度区间。 -/
namespace LucasSplit
open LucasSpan BitRace.Hidden LucasRay LucasSmooth
variable {p q n z d : ℤ}

def inside (p q m z : ℤ) : Prop :=
  1 ≤ m ∧ 1 ≤ z ∧ |p^2-q*m| ≤ 8*q ∧ |p^2-q*m| * q ≤ 2*p^3+6*p*q ∧
    abs (abs (p^2-q*m)-p*z) ≤ 6*p

def clear (p q n : ℤ) : Prop :=
  ∀ m z : ℤ, inside p q m z → ∀ t : ℤ, (t=q*z+1 ∨ t=q*z-1) → 1<t → t<n → ¬t ∣ n

theorem interval (hp : 1≤p) (hq : 2*(p+1)≤q) (ratio : p^3≤q^2)
    (hz : 1≤z) (hd : 1≤d)
    (f : p^2=q*(d*z)+p*z+z^2+d ∨ p^2=q*(d*z)-p*z+z^2-d) :
    inside p q (d*z) z := by
  have h : 0<q := by omega
  have s : d≤d*z := by nlinarith
  have t : z≤d*z := by nlinarith
  have a : q*(d*z)≤2*p^2 := by
    have i := mul_le_mul_of_nonneg_left t (by omega : 0≤p)
    have j := mul_le_mul_of_nonneg_right hq (by omega : 0≤d*z)
    rcases f with f|f <;> nlinarith only [i,j,f,s,sq_nonneg z,hz,hd]
  have b : q*z≤2*p^2 := (mul_le_mul_of_nonneg_left t h.le).trans a
  have c : q*d≤2*p^2 := (mul_le_mul_of_nonneg_left s h.le).trans a
  have l : d≤2*p := by
    apply (mul_le_mul_iff_right₀ h).mp
    nlinarith [mul_le_mul_of_nonneg_left (by omega : p≤q) (by omega : 0≤p)]
  have w : z^2≤4*p := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0<q^2)).mp
    have u : (q*z)^2≤(2*p^2)^2 := by gcongr
    nlinarith only [u,mul_le_mul_of_nonneg_left ratio (by omega : 0≤p)]
  have e : abs (abs (p^2-q*(d*z))-p*z)≤6*p := by
    have u : 0≤p*z := by positivity
    have w' := sq_nonneg z
    rw [abs_le]
    rcases le_total 0 (p^2-q*(d*z)) with r|r
    · rw [abs_of_nonneg r]
      rcases f with f|f <;> omega
    rw [abs_of_nonpos r]
    rcases f with f|f <;> omega
  have m : |p^2-q*(d*z)| * q ≤ 2*p^3+6*p*q := by
    have i := (abs_le.mp e).2
    nlinarith only [mul_le_mul_of_nonneg_right i h.le,
      mul_le_mul_of_nonneg_left b (by omega : 0≤p)]
  refine ⟨by omega,hz,?_,m,e⟩
  apply (mul_le_mul_iff_left₀ h).mp
  nlinarith [mul_le_mul_of_nonneg_right (by omega : p≤q) h.le]

theorem noPair (hp : 1≤p) (hq : 2*(p+1)≤q) (ratio : p^3≤q^2)
    (five : ¬5 ∣ p) (ok : clear p q n) {x y : ℤ}
    (hx : 1≤x) (hy : 1≤y) (sh : n+1=(p*q)^2+p*q)
    (eq : n=(q*x+1)*(q*y-1)) : False := by
  have h : 0<q := by omega
  have e : y-x=p+q*(p^2-x*y) := by
    apply mul_left_cancel₀ h.ne'
    linear_combination sh-eq
  have big : 1<q*x+1 ∧ 1<q*y-1 := by
    constructor <;> nlinarith
  have l : q*x+1<n ∧ q*y-1<n := by
    rw [eq]
    constructor <;> nlinarith [big.1,big.2]
  rcases lt_trichotomy (p^2-x*y) 0 with a|a|a
  · have v := interval hp hq ratio hy (show 1≤x*y-p^2 by omega)
      (Or.inr (by linear_combination -y*e))
    exact ok _ _ v _ (Or.inr rfl) big.2 l.2 ⟨_,eq.trans (mul_comm ..)⟩
  · rw [a,mul_zero,add_zero] at e
    have f : (2*x+p)^2=5*p^2 := by linear_combination -4*a-4*x*e
    have pr : Prime (5:ℤ) := by norm_num
    obtain ⟨u,r⟩ := pr.dvd_of_dvd_pow (show (5:ℤ) ∣ (2*x+p)^2 from ⟨_,f⟩)
    rw [r] at f
    exact five (pr.dvd_of_dvd_pow (show (5:ℤ) ∣ p^2 from ⟨u^2,by nlinarith⟩))
  · have v := interval hp hq ratio hx (show 1≤p^2-x*y by omega)
      (Or.inl (by linear_combination x*e))
    exact ok _ _ v _ (Or.inl rfl) big.1 l.1 ⟨_,eq⟩

theorem onlyThree {P Q N R : ℕ} (hp : 1≤P) (hq : 2*(P+1)≤Q)
    (ratio : P^3≤Q^2) (five : ¬(5:ℤ) ∣ (P:ℤ)) (sh : N+1=(P*Q)^2+P*Q)
    (six : 6 ∣ N+1) (sr : Support R) (dv : Q ∣ R*6)
    (ok : clear P Q N) (C : ZMod N) (test : D C R=1) : N.Prime := by
  have pos : 0<Q := by omega
  have e : Q ∣ N+1 := by rw [sh];exact dvd_add ((dvd_mul_left ..).trans
    (dvd_pow_self _ (by decide))) (dvd_mul_left ..)
  have pr := Nat.minFac_prime (by have := Nat.le_of_dvd (by omega : 0<N+1) e;omega : N≠1)
  have dn := Nat.minFac_dvd N
  obtain ⟨_,a,b⟩ := localOrder pr dn six sr C test
  rw [a] at b
  have dir := b.imp (dvd_trans dv) (dvd_trans dv)
  obtain ⟨v,hv⟩ := dn
  by_cases u : v=1
  · rwa [hv,u,mul_one]
  have bnd := Nat.le_of_dvd (by omega : 0<N+1) e
  have h : 1<v := by
    by_contra! small
    rw [show v=0 by omega,mul_zero] at hv
    omega
  obtain ⟨x,hx,_,dx,ex⟩ := BitRace.Hidden.complementary hv pr.one_lt h e dir
  obtain ⟨y,eq⟩ := dx
  obtain ⟨i,ei⟩ := (Nat.modEq_iff_dvd' hx.le).mp ex.symm
  have xe : x=Q*i+1 := by omega
  have dy : Q ∣ y+1 := by
    rw [eq,xe,add_mul,one_mul,add_assoc] at e
    exact (Nat.dvd_add_iff_right (show Q ∣ Q*i*y from dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mpr e
  obtain ⟨k,ek⟩ := dy
  have hi : 1 ≤ i := by by_contra! l;rw [show i=0 by omega,mul_zero] at xe;omega
  have hk : 1≤k := by by_contra! l;rw [show k=0 by omega,mul_zero] at ek;omega
  apply False.elim
  apply noPair (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast ratio)
    five ok (x:=i) (y:=k) (by omega) (by omega) (by exact_mod_cast sh)
  rw [eq,xe]
  have yk : (y:ℤ)+1=Q*(k:ℤ) := by exact_mod_cast ek
  rw [←yk,add_sub_cancel_right]
  push_cast
  rfl

theorem threeFamily {N j : ℕ} (lo : 2≤j) (s : j%6=2 ∨ j%6=4 ∨ j%6=5)
    (shape : N+1=(6^j)^4+(6^j)^2) :
    N.Prime ↔ clear ((4:ℤ)^j) ((9:ℤ)^j) N ∧
      ∃ C : ZMod N, D C (3^(2*j-1))=1 := by
  have big : ∀ i : ℕ, 2 ≤ i → 2*(4^i+1)≤9^i := by
    intro i h
    induction i, h using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ,pow_succ];omega
  have ratio : (4^j)^3 ≤ (9^j)^2 := by
    rw [←pow_mul,←pow_mul,mul_comm j 3,mul_comm j 2,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have e : (6^j)^2=4^j*9^j := by rw [←pow_mul,mul_comm,pow_mul,←mul_pow];rfl
  have sh : N+1=(4^j*9^j)^2+4^j*9^j := by rw [←e,shape];ring
  have d : 3^(2*j-1)*3=9^j := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤2*j),pow_mul];rfl
  have dv : 9^j ∣ 3^(2*j-1)*6 := ⟨2,by rw [←d];ring⟩
  obtain ⟨v,hv⟩ := pow_dvd_pow 4 (show 1≤j by omega)
  have eq : N+1=6*(2*v*(4^j*9^j+1)*3^(2*j-1)) := by
    rw [sh,←d,hv,pow_one];ring
  constructor
  · intro pr
    have res := LucasSpan.residues s shape
    refine ⟨?_,D (LucasSpan.seed N : ZMod N) (2*v*(4^j*9^j+1)),?_⟩
    · intro m z _ t _ ht lt dv
      have pos : t=t.toNat := by omega
      rw [pos] at dv
      have l : t.toNat ∣ N := by exact_mod_cast dv
      rcases (Nat.dvd_prime pr).mp l with a|a <;> omega
    · rw [LucasBlend.compose]
      exact LucasSpan.hit pr eq res _ (LucasSpan.input res)
  · rintro ⟨ok,C,ht⟩
    apply onlyThree (by exact Nat.one_le_pow j 4 (by decide) : 1≤4^j) (big j lo) ratio _ sh ⟨_,eq⟩ _ dv _ C ht
    · push_cast
      intro a
      have pr : Prime (5:ℤ) := by norm_num
      exact (by decide : ¬(5:ℤ) ∣ 4) (pr.dvd_of_dvd_pow a)
    · simpa using supported 0 (2*j-1)
    · push_cast
      exact ok

end LucasSplit

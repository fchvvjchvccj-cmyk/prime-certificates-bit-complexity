import LucasSparseGuard
/-! 从一处正负余类到免格判素。 -/
namespace LucasSparseEnd
open LucasSparse LucasSparseWalk LucasSparseGuard
variable {n B d P x y j l h : ℕ}

def Bound (j l h : ℕ) : Prop :=
  198≤(7:ℤ)^l ∧ (∀ i<h-1, (6:ℤ)^i*2≤(7:ℤ)^l) ∧
  (∀ i, 1 ≤ i → i ≤ h → ¬ (7:ℤ)^l ∣ term (-197) 0 1 i ^2) ∧
  scale h*(2*7^j)<((7:ℤ)^l)^h

theorem reject (bnd : Bound j l h) {a b : ℤ} (ha : 1≤a) (hb : 1≤b)
    (eq : let u : ℤ := 2*7^j
          let p : ℤ := 7^l
          (3*u^2)*(4*p*u)+197*u=(4*p*u)*(a*b)+b-a) : False := by
  let u : ℤ := 2*7^j
  let p : ℤ := 7^l
  have hu : 0<u := by unfold u;positivity
  obtain ⟨large,size,guard,stop⟩ := bnd
  obtain ⟨x,t,hx,ht,cap,eqx⟩ := witness hu large ha hb eq
  apply descent eqx ht hu (by positivity) cap size _ stop
  intro i hi
  cases i with
  | zero => rw [term];exact le_trans (by omega : 1≤u) (le_abs_self _)
  | succ i =>
    have v : 4*p*t-197 ≡ -197 [ZMOD p] := by
      rw [Int.modEq_iff_dvd];exact ⟨-4*t,by ring⟩
    have c : p* |t|≤u := (le_mul_of_one_le_right (by unfold p;positivity) hx).trans cap
    exact safe eqx (j:=j) rfl v ht c _ (guard _ (by omega) hi)

theorem noPair (bnd : Bound j l h) (dd : d=2*7^j) (bb : B=4*7^l*d)
    (shape : n+1=B*(3*d^2*B+197*d))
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
  have e : 3*d^2*B+197*d+a=B*(a*b)+b := by
    apply Nat.eq_of_mul_eq_mul_left hB
    rw [mul_add,←shape,xy,show x=B*a+1 by omega]
    nlinarith only [congrArg (fun z : ℕ => (B*a+1)*z) eb]
  rw [bb,dd] at e
  apply reject bnd (a:=a) (b:=b) (by omega) (by omega)
  dsimp only
  rw [eq_sub_iff_add_eq];exact_mod_cast e

theorem prime (bnd : Bound j l h) (dd : d=2*7^j) (bb : B=4*7^l*d)
    (gt : 1<n) (shape : n+1=B*(3*d^2*B+197*d))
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
end LucasSparseEnd

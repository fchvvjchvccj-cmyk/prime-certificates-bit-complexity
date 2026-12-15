import ForkGate

/-! 两个相邻辅助数的短商终检。 -/
namespace BitRace.ForkGate
open BitRace.Hidden BitRace.TwinTrace

theorem sumImpossible {B a b t : ℕ} (pa : 1≤a) (pb : 1≤b) (big : 4≤B)
    (dv : B^2 ∣ t) (small : t<B^2*(B-1)) (eq : t+1=(1+B*a)*(1+B*b)) : False := by
  have split : t=B^2*(a*b)+B*(a+b) := by nlinarith
  have d := Nat.dvd_sub dv (dvd_mul_right (B^2) (a*b))
  rw [split,Nat.add_sub_cancel_left] at d
  rw [sq] at d
  have lo := Nat.le_of_dvd (by omega : 0<a+b) (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<B) d)
  have prod : B-1 ≤ a*b := by nlinarith [Nat.sub_add_cancel (by omega : 1≤B)]
  have := Nat.mul_le_mul_left (B^2) prod
  omega

theorem aligned {B a b t : ℕ} (pa : 1≤a) (pb : 1≤b) (big : 4≤B)
    (dv : B^2 ∣ t) (small : t<B^2*(B-1)) (eq : t+B*a=B^2*(a*b)+B*b) :
    t=(B*a)^2 := by
  have prod : a*b<B := by
    by_contra! bad
    have h : B*(B-1)*(a*b) ≤ t := by
      have z := Nat.sub_add_cancel (by omega : 1≤B)
      have j := congrArg (fun v => B*v*(a*b)) z
      have l : B*a≤B*(a*b) := Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
    have w := Nat.mul_le_mul_left (B*(B-1)) bad
    nlinarith
  have la : a<B := by nlinarith
  have lb : b<B := by nlinarith
  obtain ⟨k,hk⟩ := dv
  have e : B*k+a=B*(a*b)+b := Nat.eq_of_mul_eq_mul_left (by omega : 0<B) (by nlinarith)
  have z := congrArg (· % B) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb] at z
  subst b
  nlinarith

theorem plusEnd {r t B : ℕ} (shape : r=t+1) (pos : 1<r) (big : 4≤B)
    (dv : B^2 ∣ t) (small : t<B^2*(B-1))
    (all : ∀ q, Nat.Prime q → q ∣ r → B ∣ q-1) : r.Prime := by
  let q := r.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  have d : q ∣ r := Nat.minFac_dvd r
  obtain ⟨y,hy⟩ := d
  by_cases one : y=1
  · rwa [hy,one,mul_one]
  have yp : 1<y := by
    have : y≠0 := by intro h;rw [h,mul_zero] at hy;omega
    omega
  obtain ⟨a,ha⟩ := all q pr ⟨y,hy⟩
  have qp := pr.one_lt
  have qa : q=1+B*a := by omega
  have pa : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha;omega
  have d1 : B ∣ t := dvd_trans (dvd_pow_self B (by decide : 2≠0)) dv
  have dex : t=B*a*y+(y-1) := by rw [qa,add_mul,one_mul] at hy; omega
  have dd := Nat.dvd_sub d1 (dvd_mul_of_dvd_left (dvd_mul_right B a) y)
  rw [dex,Nat.add_sub_cancel_left] at dd
  obtain ⟨b,hb⟩ := dd
  have pb : 1≤b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb;omega
  exact (sumImpossible pa pb big dv small (by rw [←shape,hy,qa,show 1+B*b=y by omega])).elim

theorem minusEnd {p t B : ℕ} (shape : p+1=t) (pos : 1<p) (big : 4≤B)
    (dv : B^2 ∣ t) (small : t<B^2*(B-1)) (ns : ∀ x : ℕ, t≠x^2)
    (all : ∀ q, Nat.Prime q → q ∣ p → Signed B q) : p.Prime := by
  let q := p.minFac
  have pr : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v,hv⟩ := (show q ∣ p from Nat.minFac_dvd p)
  by_cases one : v=1
  · rwa [hv,one,mul_one]
  have vp : 1<v := by
    have : v≠0 := by intro h;rw [h,mul_zero] at hv;omega
    omega
  have d1 : B ∣ p+1 := by rw [shape]; exact dvd_trans (dvd_pow_self B (by decide : 2≠0)) dv
  obtain ⟨x,hx,lt,⟨y,eq⟩,hit⟩ := complementary hv pr.one_lt vp d1 (all q pr ⟨v,hv⟩)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hx.le).mp hit.symm
  have xa : x=1+B*a := by omega
  have pa : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have e : p+1=y+1+B*a*y := by rw [eq,xa,add_mul,one_mul];omega
  have d := Nat.dvd_sub d1 (dvd_mul_of_dvd_left (dvd_mul_right B a) y)
  rw [e,Nat.add_sub_cancel] at d
  obtain ⟨b,hb⟩ := d
  have pb : 1≤b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  exact (ns _ (aligned pa pb big dv small (by nlinarith [congrArg (fun z => B*a*z) hb]))).elim

end BitRace.ForkGate

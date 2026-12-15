import TwinMirror

/-! 奇阶给出的符号可借奇偶性升一位。边界由两个有向因子的积限制。 -/
namespace BitRace.GaussGate
open BitRace.Hidden BitRace.TwinTrace

def Window (r H : ℕ) := 2*H≤r+1 ∧ 5*H≠2*r+2

theorem inside {r H : ℕ} (bound : 5*H<2*r+2) : Window r H := by
  unfold Window
  omega

theorem squeeze {r H a b : ℕ} (ha : 1≤a) (hb : 1≤b) (hr : 2≤r) (hh : 1≤H)
    (bound : Window r H) (eq : 2*r*(a*b)+b+3*H=4*r*H+a) : False := by
  have u : a ≤ a*b := by nlinarith
  have v : b ≤ a*b := by nlinarith
  have w : a*b < 2*H := by
    by_contra! no
    have j := Nat.mul_le_mul_left (2*r-1) no
    have k := congrArg (· * (a*b)) (show 2*r-1+1=2*r by omega)
    have l := congrArg (· * (2*H)) (show 2*r-1+1=2*r by omega)
    rw [add_mul,one_mul] at k l
    nlinarith
  have low : a < b+3*H := by omega
  have high := Nat.mul_le_mul_left (2*r) (show a*b+1≤2*H by omega)
  rw [mul_add,mul_one] at high
  have l : 2*r+a ≤ b+3*H := by nlinarith
  obtain ⟨small,exc⟩ := bound
  have one : a=1 := by
    by_contra bad
    have z := Nat.mul_le_mul_right b (show 2≤a by omega)
    omega
  subst a
  rw [one_mul] at w eq
  have near : b+1=2*H := by
    by_contra bad
    have z := Nat.mul_le_mul_left (2*r) (show b+2≤2*H by omega)
    nlinarith
  apply exc
  nlinarith [congrArg (fun i => 2*r*i) near]

theorem lift {p r : ℕ} (ro : r%2=1) (odd : ¬2 ∣ p)
    (dir : Signed r p) : Signed (2*r) p := by
  have h : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  rcases dir with e|e
  · exact .inl (h.mul_dvd_of_dvd_of_dvd (by omega) e)
  · exact .inr (h.mul_dvd_of_dvd_of_dvd (by omega) e)

theorem finish {n r H : ℕ} (rp : r.Prime) (ro : r%2=1)
    (hh : 1≤H) (bound : Window r H) (shape : n+1=2*H*r*(4*r-3))
    (wit : ∃ p, Nat.Prime p ∧ p ∣ n ∧ Signed r p) : n.Prime := by
  have hr := rp.one_lt
  have split : n+1=2*r*(H*(4*r-3)) := by rw [shape]; ring
  have dv : 2*r ∣ n+1 := ⟨_,split⟩
  have odd : ¬ 2 ∣ n := by
    have : 2 ∣ n+1 := dvd_trans (dvd_mul_right 2 r) dv
    omega
  obtain ⟨p,hp,⟨q,pq⟩,dir⟩ := wit
  have pos : 0<n := by omega
  by_cases one : q=1
  · rwa [pq,one,mul_one]
  have qp : 1<q := by
    have : q≠0 := by intro e; rw [e,mul_zero] at pq; omega
    omega
  have po : ¬ 2 ∣ p := fun d => odd (dvd_trans d ⟨q,pq⟩)
  obtain ⟨x,hx,lt,⟨y,eq⟩,hit⟩ := complementary pq hp.one_lt qp dv (lift ro po dir)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hx.le).mp hit.symm
  have xa : x=1+2*r*a := by omega
  have pa : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have e : 2*r*(H*(4*r-3))=y+1+2*r*a*y := by
    rw [← split,eq,xa,add_mul,one_mul];omega
  have d := Nat.dvd_sub (dvd_mul_right (2*r) (H*(4*r-3)))
    (dvd_mul_of_dvd_left (dvd_mul_right _ a) y)
  rw [e,Nat.add_sub_cancel] at d
  obtain ⟨b,hb⟩ := d
  have pb : 1≤b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  rw [hb,mul_assoc (2*r) a y,← mul_add] at e
  have k := Nat.eq_of_mul_eq_mul_left (by positivity) e
  have l := congrArg (a*·) hb
  have m := congrArg (H*·) (show 4*r-3+3=4*r by omega)
  exfalso
  apply squeeze pa pb hr hh bound
  nlinarith

end BitRace.GaussGate

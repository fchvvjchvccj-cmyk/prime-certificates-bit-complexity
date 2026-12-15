import StarTail
import GaussStable

/-! 一处主方向即足够。此分支不需要另外三份辅助素性或主单位保护。 -/
namespace BitRace.Star
open BitRace.Hidden BitRace.TwinTrace BitRace.GaussGate

theorem single {n r : ℕ} (rp : r.Prime) (ro : r%2=1) (rm : r%5=3)
    (shape : n+1=r^4+r^2)
    (wit : ∃ p, Nat.Prime p ∧ p ∣ n ∧ Signed r p) : n.Prime := by
  have dv : 2*r ∣ n+1 := by
    rw [shape,show r^4+r^2=r*(r*(r^2+1)) by ring]
    have h : 2 ∣ r^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,ro]
    rw [mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)
  have odd : ¬ 2 ∣ n := by
    have : 2 ∣ n+1 := dvd_trans (dvd_mul_right 2 r) dv
    omega
  obtain ⟨p,hp,⟨q,pq⟩,dir⟩ := wit
  by_cases one : q=1
  · rwa [pq,one,mul_one]
  have qp : 1<q := by
    have : q≠0 := by intro e; rw [e,mul_zero] at pq; omega
    omega
  have po : ¬ 2 ∣ p := fun d => odd (dvd_trans d ⟨q,pq⟩)
  obtain ⟨x,hx,_,⟨y,eq⟩,hit⟩ := complementary pq hp.one_lt qp dv (lift ro po dir)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hx.le).mp hit.symm
  have xa : x=1+2*r*a := by omega
  have pa : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have d := Nat.dvd_sub dv (dvd_mul_of_dvd_left (dvd_mul_right (2*r) a) y)
  rw [eq,xa,add_mul,one_mul,add_right_comm,Nat.add_sub_cancel] at d
  obtain ⟨b,hb⟩ := d
  have pb : 1≤b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  exfalso
  apply opposite rp (a:=2*a) (b:=2*b) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have e : (x:ℤ)=1+2*r*a := by exact_mod_cast xa
  have f : (y:ℤ)+1=2*r*b := by exact_mod_cast hb
  have g : (x:ℤ)*y+1=(r:ℤ)^4+r^2 := by rw [eq] at shape;exact_mod_cast shape
  rw [e,show (y:ℤ)=2*r*b-1 by omega] at g
  linear_combination g

theorem tracePrime {n r : ℕ} (rp : r.Prime) (ro : r%2=1) (rm : r%5=3)
    (shape : n+1=r^4+r^2) (x : ZMod n) (ne : x≠2) (hit : D x r=2) :
    n.Prime := by
  have d : r ∣ n+1 := by
    rw [shape]
    exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have cp := rp.coprime_iff_not_dvd.mpr (show ¬r ∣ n from fun h =>
    rp.not_dvd_one (by simpa using Nat.dvd_sub d h))
  have odd : ¬2 ∣ n := by
    have h : (n+1)%2=0 := by rw [shape,Nat.add_mod,Nat.pow_mod r 4,Nat.pow_mod r 2,ro]
    omega
  exact single rp ro rm shape (witness (by omega) odd rp cp x ne hit)

end BitRace.Star

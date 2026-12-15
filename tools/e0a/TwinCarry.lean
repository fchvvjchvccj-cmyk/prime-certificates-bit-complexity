import TwinPrime

/-! 即使只验 f r 阶，余下的 H 倍也能由低位算术直接排除。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover

theorem squeeze {a b H f r : ℕ} (pa : 1≤a) (pb : 1≤b) (ph : 0<H)
    (pf : 4≤f) (large : 4*H≤r)
    (eq : f*r*(a*b)+b+3*H=4*r*H+a) : False := by
  have ha : a ≤ a*b := by nlinarith
  have hb : b ≤ a*b := by nlinarith
  have fr : 4*r ≤ f*r := by gcongr
  have ab : a*b < H := by
    by_contra! bad
    have gt : 1 ≤ 4*r := by omega
    have l := Nat.mul_le_mul_right (a*b) fr
    have v := Nat.mul_le_mul_left (4*r-1) bad
    have e : 4*r-1+1=4*r := by omega
    have y := congrArg (· * H) e
    have z := congrArg (· * (a*b)) e
    rw [add_mul,one_mul] at y z
    omega
  have e : r ∣ b+3*H-a := by
    have t := Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left r 4) H)
      (dvd_mul_of_dvd_left (dvd_mul_left r f) (a*b))
    rwa [show 4*r*H-f*r*(a*b)=b+3*H-a by omega] at t
  have h := Nat.le_of_dvd (by omega : 0<b+3*H-a) e
  omega

theorem noGrid {n f r H : ℕ} (pr : 1<r) (ph : 0<H) (pf : 4≤f)
    (large : 4*H≤r) (split : n+1=f*r*(H*(4*r-3))) : Screen n (f*r) := by
  intro x hx lt dv hit
  obtain ⟨y,prod⟩ := dv
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hx.le).mp hit.symm
  have xa : x=1+f*r*a := by omega
  have pa : 1≤a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have eq : f*r*(H*(4*r-3))=y+1+f*r*a*y := by
    rw [← split,prod,xa,add_mul,one_mul];omega
  have d := Nat.dvd_sub (dvd_mul_right (f*r) (H*(4*r-3)))
    (dvd_mul_of_dvd_left (dvd_mul_right (f*r) a) y)
  rw [eq,Nat.add_sub_cancel] at d
  obtain ⟨b,hb⟩ := d
  have pb : 1≤b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  rw [hb,mul_assoc (f*r) a y,← mul_add] at eq
  have k := Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have z : 4*r-3+3=4*r := by omega
  apply squeeze pa pb ph pf large
  have l := congrArg (a*·) hb
  have m := congrArg (H*·) z
  nlinarith

end BitRace.TwinTrace

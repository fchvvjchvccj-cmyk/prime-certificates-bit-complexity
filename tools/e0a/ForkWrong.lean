import ForkAux

/-! 固定 F 为三十二时，连单个错误方向也可在长链前排除。 -/
namespace BitRace.ForkGate
open BitRace.TwinTrace

theorem bounded {p n q y a : ℕ} (large : 100000≤p)
    (form : n=128*p^2+416*p+319) (prod : n=q*y)
    (qa : p*a≤q+1) (yl : p≤y+319) : a≤200 := by
  have k : p*3≤4*y := by omega
  have qp : q≤200*p-2 := by
    by_contra! bad
    have t := Nat.mul_le_mul_right (200*p-1) k
    have e := Nat.mul_le_mul_right y (show 200*p-1≤q by omega)
    have h1 := congrArg (· * y) (show 200*p-1+1=200*p by omega)
    have h2 := congrArg (· * p) (show 200*p-1+1=200*p by omega)
    nlinarith
  by_contra! high
  have z := Nat.mul_le_mul_left p high
  nlinarith

theorem noWrong {n p q : ℕ} (large : 100000≤p) (form : n=128*p^2+416*p+319)
    (free : ¬319 ∣ n) (qp : 1<q) (dv : q ∣ n) : ¬Signed p q := by
  obtain ⟨y,hy⟩ := dv
  have yd : 0<y := by
    by_contra! no
    rw [show y=0 by omega,mul_zero] at hy
    omega
  have rem : p ∣ n-319 := ⟨128*p+416,by rw [form,Nat.add_sub_cancel];ring⟩
  have qn : q ∣ n := ⟨y,hy⟩
  rintro (d|d)
  · obtain ⟨a,ha⟩ := d
    have eq : q=p*a+1 := by omega
    have pa : 1≤a := by by_contra! no;rw [show a=0 by omega,mul_zero] at eq;omega
    have yl : p≤y+319 := by
      by_contra! bad
      have e : n=p*(a*y)+y := by rw [hy,eq,add_mul,one_mul,mul_assoc]
      have f : n=p*(128*p+416)+319 := by rw [form];ring
      have z := congrArg (· % p) (e.symm.trans f)
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (show y<p by omega),
        Nat.mod_eq_of_lt (show 319<p by omega)] at z
      exact free ⟨q,by rw [hy,z,mul_comm]⟩
    have cap := bounded large form hy (by omega : p*a≤q+1) yl
    have d1 : q ∣ 319*a^2+128-416*a := by
      have e : n*a^2 = q*(128*(p*a)+416*a-128)+(319*a^2+128-416*a) := by
        have u := Nat.sub_add_cancel (show 128≤128*(p*a)+416*a by omega)
        have v := Nat.sub_add_cancel (show 416*a≤319*a^2+128 by nlinarith)
        rw [form,eq]
        nlinarith [congrArg (fun x => (p*a+1)*x) u]
      have de := Nat.dvd_sub (dvd_mul_of_dvd_left qn (a^2))
        (dvd_mul_right q (128*(p*a)+416*a-128))
      rwa [e,Nat.add_sub_cancel_left] at de
    have u := Nat.sub_add_cancel (show 416*a≤319*a^2+128 by nlinarith)
    have l := Nat.le_of_dvd (by nlinarith : 0<319*a^2+128-416*a) d1
    nlinarith
  · obtain ⟨a,ha⟩ := d
    have pa : 1≤a := by by_contra! no;rw [show a=0 by omega,mul_zero] at ha;omega
    have yl : p≤y+319 := by
      have d1 : p ∣ n+y := ⟨a*y,by rw [hy,← mul_assoc,←ha,add_mul,one_mul]⟩
      have de := Nat.dvd_sub d1 rem
      rw [show n+y-(n-319)=y+319 by omega] at de
      exact Nat.le_of_dvd (by omega) de
    have cap := bounded large form hy (by omega : p*a≤q+1) yl
    have d1 : q ∣ 319*a^2+416*a+128 := by
      have e : n*a^2=q*(128*(p*a)+416*a+128)+(319*a^2+416*a+128) := by
        rw [form]
        nlinarith [congrArg (fun x => x*(128*(p*a)+416*a+128)) ha]
      have de := Nat.dvd_sub (dvd_mul_of_dvd_left qn (a^2))
        (dvd_mul_right q (128*(p*a)+416*a+128))
      rwa [e,Nat.add_sub_cancel_left] at de
    have l := Nat.le_of_dvd (by omega : 0<319*a^2+416*a+128) d1
    nlinarith

end BitRace.ForkGate

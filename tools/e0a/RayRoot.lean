import PlusFive
/-! 从输入多项式提取公开二十四阶根。 -/
namespace BitRace.Ray
variable {R : Type*} [CommRing R]

def root (t h : R) := t*(h^3-2*h)

theorem square {t h : R} (e : h^4+1=h^2) (b : h=3*t^2) : (root t h)^2=h := by
  unfold root
  linear_combination t^2*(h^2-3)*e-b

theorem sparse {t h : R} (e : h^4+1=h^2) (b : h=3*t^2) :
    let z := root t h
    z^3= -t*(h^2+1) ∧ z^5= -t*(h^3+h) ∧ z^7=t*(1-2*h^2) ∧
    z^9=t*(h-2*h^3) ∧ z^11=t*(2-h^2) ∧ z^12= -1 := by
  let z := root t h
  have a : z^2=h := square e b
  have c : z^3= -t*(h^2+1) := by
    rw [show z^3=z*z^2 by ring,a]
    unfold z root
    linear_combination t*e
  have d : z^5= -t*(h^3+h) := by rw [show z^5=z^3*z^2 by ring,c,a];ring
  have f : z^7=t*(1-2*h^2) := by
    rw [show z^7=z^5*z^2 by ring,d,a]
    linear_combination -t*e
  have g : z^9=t*(h-2*h^3) := by rw [show z^9=z^7*z^2 by ring,f,a];ring
  refine ⟨c,d,f,g,?_,?_⟩
  · change z^11=_
    rw [show z^11=z^9*z^2 by ring,g,a]
    linear_combination -2*t*e
  · change z^12=_
    rw [show z^12=(z^2)^6 by ring,a]
    linear_combination (h^2+1)*e

theorem order {t h : R} (e : h^4+1=h^2) (b : h=3*t^2)
    (u : (-1:R)≠1) (v : (3:R)≠0) : orderOf (root t h)=24 := by
  let z := root t h
  have a : z^2=h := square e b
  have c : z^12= -1 := (sparse e b).2.2.2.2.2
  have d : orderOf z ∣ 24 := orderOf_dvd_of_pow_eq_one
    (by rw [show z^24=(z^12)^2 by ring,c];ring)
  have f : ¬ orderOf z ∣ 12 := fun h => u (c.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have g : ¬ orderOf z ∣ 8 := by
    intro hh
    have p := orderOf_dvd_iff_pow_eq_one.mp hh
    rw [show z^8=(z^2)^4 by ring,a] at p
    apply v
    linear_combination (h^2+2)*e-(h^2+1)*p
  exact (show ∀ n : ℕ, n ∣ 24 → ¬n ∣ 12 → ¬n ∣ 8 → n=24 from by
    intro n h
    have := Nat.le_of_dvd (by decide) h
    interval_cases n <;> revert h <;> decide) _ d f g

theorem localOrder {q H t n : ℕ} (p : q.Prime) (d : q ∣ n) (shape : n+H^2=H^4+1)
    (b : H=3*t^2) (et : 2 ∣ t) : orderOf (root (t:ZMod q) H)=24 := by
  have z := congrArg (fun i : ℕ => (i:ZMod q)) shape
  push_cast at z
  rw [(ZMod.natCast_eq_zero_iff n q).mpr d,zero_add] at z
  have nn : ¬q ∣ H := by
    intro a
    rw [(ZMod.natCast_eq_zero_iff H q).mpr a] at z
    have : Fact q.Prime := ⟨p⟩
    norm_num at z
  apply order z.symm (by rw [b];push_cast;rfl)
  · intro a
    have j : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -a)
    apply nn
    rw [b];exact dvd_mul_of_dvd_right (j.trans (et.trans (dvd_pow_self t (by decide)))) _
  · intro a
    have j : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa)
    apply nn
    rw [b];exact j.trans (dvd_mul_right _ _)
end BitRace.Ray

import RaceRadixAudit

/-! 一次迹同余的充要性，不预设输入素性。 -/
namespace BitRace.Coupled
open OrbitEnd.Joint.SumGate PlusTrace
variable {K : Type} [Field K] {x y : K}

theorem restore {d L : ℕ} (hd : 0<d)
    (rad : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ L) :
    orderOf (x^d)=L ↔ orderOf x=d*L := by
  constructor
  · intro h
    rw [orderOf_pow' x hd.ne'] at h
    let g := (orderOf x).gcd d
    have cp : L.Coprime (d/g) := h ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)
    have one : d/g=1 := by
      by_contra ne
      obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd ne
      have pl := rad p pr (dv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right ..)))
      exact pr.ne_one ((cp.of_dvd_left pl).eq_one_of_dvd dv)
    have eg : g=d := by simpa [g] using
      (show g*1=d by rw [←one,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)])
    have dv : d ∣ orderOf x := eg ▸ (show g ∣ orderOf x from Nat.gcd_dvd_left ..)
    rw [←h,Nat.gcd_eq_right dv,Nat.mul_div_cancel' dv]
  · intro h
    rw [orderOf_pow_of_dvd hd.ne' (show d ∣ orderOf x by rw [h];exact dvd_mul_right ..),
      h,Nat.mul_div_cancel_left _ hd]

theorem fourteen (two : (2:K)≠0) (seven : (7:K)≠0) (inv : x*y=1) :
    cubic (-(x+y))=0 ↔ orderOf x=14 := by
  have id : (x+1)*x^3*cubic (-(x+y))= -(x^7+1) := by
    unfold cubic
    rw [mul_assoc,show x^3*((-(x+y))^3+( -(x+y))^2-2* (-(x+y))-1)=
        -(x^2+1)^3+x*(x^2+1)^2+2*x^2*(x^2+1)-x^3 by
          rw [←show x*(x+y)=x^2+1 by linear_combination inv];ring]; ring
  have flip : (-1:K)≠1 := by intro h; apply two;linear_combination -h
  constructor
  · intro h
    have eq : x^7= -1 := by rw [h] at id;linear_combination id
    have top : x^14=1 := by rw [show 14=7*2 by decide,pow_mul,eq];ring
    have no : ¬orderOf x ∣ 7 := fun dv => flip (eq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dv))
    have no2 : ¬orderOf x ∣ 2 := by
      intro dv
      have e := orderOf_dvd_iff_pow_eq_one.mp dv
      have a : x= -1 := by
        rw [show 7=2*3+1 by decide,pow_succ,pow_mul,e,one_pow,one_mul] at eq;exact eq
      rw [a] at inv h
      rw [show y= -1 by linear_combination -inv] at h
      unfold cubic at h;apply seven;linear_combination h
    have dv := orderOf_dvd_of_pow_eq_one top
    have le := Nat.le_of_dvd (by decide : 0<14) dv
    generalize orderOf x = j at *
    interval_cases j <;> first | rfl | contradiction
  · intro h
    have top : (x^7)^2=1 := by rw [←pow_mul,show 7*2=14 by decide,←h,pow_orderOf_eq_one]
    have eq : x^7+1=0 := by
      have z : (x^7-1)*(x^7+1)=0 := by linear_combination top
      exact (mul_eq_zero.mp z).resolve_left fun e => by
        have dv := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp e)
        rw [h] at dv;contradiction
    have ne : x+1≠0 := by
      intro e
      have a : x^2=1 := by rw [eq_neg_of_add_eq_zero_left e];ring
      have dv := orderOf_dvd_of_pow_eq_one a
      rw [h] at dv;contradiction
    rw [eq,neg_zero] at id
    exact (mul_eq_zero.mp id).resolve_left (mul_ne_zero ne (pow_ne_zero _ (left_ne_zero_of_mul_eq_one inv)))

theorem terminal (two : (2:K)≠0) (seven : (7:K)≠0) (inv : x*y=1) (s k : ℕ) :
    cubic (-(pair (x+y) (2^s*7^k)).1)=0 ↔ orderOf x=2^(s+1)*7^(k+1) := by
  let d := 2^s*7^k
  have h : x^d*y^d=1 := by rw [←mul_pow,inv,one_pow]
  rw [pair_eq inv]
  change cubic (-(x^d+y^d))=0 ↔ _
  rw [fourteen two seven h,restore (by unfold d;positivity) _]
  · unfold d;rw [pow_succ,pow_succ];ring
  intro p hp dv
  rcases hp.dvd_mul.mp dv with a|a
  · exact (hp.dvd_of_dvd_pow a).trans (by decide : 2 ∣ 14)
  · exact (hp.dvd_of_dvd_pow a).trans (by decide : 7 ∣ 14)
end BitRace.Coupled

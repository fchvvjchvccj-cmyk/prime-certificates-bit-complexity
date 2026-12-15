import RaceDuo

/-! 只需一枚元素给出最高二部。第二枚只在提供额外降阶时才需要。 -/
namespace BitRace.Duo
open BitRace.CubicGate.Actual.Parts
variable {n r s t N k : ℕ}

theorem half {R : Type*} [CommRing R] {x y z : R} (hk : 2*k=n+1)
    (unit : IsUnit (x*y)) (a : x^k=z) (b : y^k= -z) (c : z^2=x*y) :
    x^n=y ∧ (x*y)^((n-1)/2)= -1 ∧ x^((n^2-1)/2)= -1 := by
  have h : x^(n+1)=x*y := by rw [←hk,mul_comm,pow_mul,a,c]
  have m : x^n=y := (isUnit_of_mul_isUnit_left unit).mul_right_inj.mp
    (by rw [←pow_succ',h])
  have p : (x*y)^((n-1)/2)= -1 := by
    apply unit.mul_right_inj.mp
    rw [←pow_succ',show (n-1)/2+1=k by omega,mul_pow,a,b,←c]
    ring
  refine ⟨m,p,?_⟩
  have e : (n^2-1)/2=(n+1)*((n-1)/2) := by
    have j : n=2*((n-1)/2)+1 := by omega
    have d : n^2=2*((n+1)*((n-1)/2))+1 := by
      generalize (n-1)/2 = l at *
      rw [j]
      ring
    omega
  rw [e,pow_mul,h,p]

theorem aligned {R : Type*} [Monoid R] {x : R} {i j : ℕ}
    (unit : IsUnit x) (h : x^i=x^j) : i ≡ j [MOD orderOf x] := by
  have aux (a b : ℕ) (le : a≤b) (eq : x^a=x^b) : a ≡ b [MOD orderOf x] := by
    apply (Nat.modEq_iff_dvd' le).mpr
    apply orderOf_dvd_of_pow_eq_one
    apply (unit.pow a).mul_right_inj.mp
    rw [←pow_add,Nat.add_sub_of_le le,mul_one,eq]
  rcases le_total i j with h'|h'
  · exact aux _ _ h' h
  · exact (aux _ _ h' h.symm).symm

theorem both {a b i j : ℕ} (ha : i ≡ j [MOD a]) (hb : i ≡ j [MOD b]) :
    i ≡ j [MOD Nat.lcm a b] := by
  rcases le_total i j with h|h
  · rw [Nat.modEq_iff_dvd' h] at *
    exact Nat.lcm_dvd ha hb
  · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' h).mp ha.symm)
      ((Nat.modEq_iff_dvd' h).mp hb.symm))).symm

theorem pair {R : Type*} [CommRing R] {x y : R} (L : List Part)
    (big : 1<n) (pr : r.Prime) (dv : r ∣ n) (eq : n^2=N+1)
    (split : N=2^s*(2*t+1)) (neg : (-1:R)≠1)
    (hx : x^(N/2)= -1) (hy : y^N=1)
    (dir : (x^r=x ∧ y^r=y) ∨ (x^r=x^n ∧ y^r=y^n))
    (take : mass L ∣ 2*t+1)
    (drop : ∀ u ∈ L, 0<u.size ∧ Rough u ∧ (x^(N/u.size)≠1 ∨ y^(N/u.size)≠1))
    (cap : n^2<(2^s*gain L+1)^3) (ev : 2 ∣ N) : n.Prime := by
  have pos : 0<N := by nlinarith
  have top : x^N=1 := by
    conv => lhs;rw [←Nat.div_mul_cancel ev,pow_mul,hx]
    ring
  have ux : IsUnit x := isUnit_of_dvd_unit (dvd_pow_self _ pos.ne') (by rw [top];exact isUnit_one)
  have uy : IsUnit y := isUnit_of_dvd_unit (dvd_pow_self _ pos.ne') (by rw [hy];exact isUnit_one)
  let E := Nat.lcm (orderOf x) (orderOf y)
  have de : E ∣ N := Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one top) (orderOf_dvd_of_pow_eq_one hy)
  have dx : orderOf x ∣ E := Nat.dvd_lcm_left ..
  have dy : orderOf y ∣ E := Nat.dvd_lcm_right ..
  have fd : 2^s ∣ E := Thirteen.forceTwo split de (fun h =>
    neg (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp (dx.trans h))))
  have lower : 2^s*gain L≤E := by
    apply score L pos split fd de take
    intro u h
    obtain ⟨up,b,ne⟩ := drop u h
    exact ⟨up,fun yes => ne.elim
      (fun z => z (orderOf_dvd_iff_pow_eq_one.mp (dx.trans yes)))
      (fun z => z (orderOf_dvd_iff_pow_eq_one.mp (dy.trans yes))),b⟩
  apply cube big pr dv _ _ lower cap
  · rcases dir with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl (both (aligned ux (a.trans (pow_one _).symm)) (aligned uy (b.trans (pow_one _).symm)))
    · exact Or.inr (both (aligned ux a) (aligned uy b))
  · rw [eq]
    simpa using (Nat.modEq_zero_iff_dvd.mpr de).add_right 1

end BitRace.Duo

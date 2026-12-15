import LucasSpan

/-! 一个迹字段。截点不必是整层六倍。 -/
namespace LucasSpan
open BitRace.Hidden LucasRay LucasSmooth LucasBlend LucasDelta LucasBraid LucasQuart
variable {n p H Z R k : ℕ}

theorem hit (hn : n.Prime) (eq : n+1=6*k) (res : n%13=11 ∨ n%13=6)
    (t : ZMod n) (h : 13*t= -1) : D t k=1 := by
  let : Fact n.Prime := ⟨hn⟩
  have nz : (13:ZMod n)≠0 := by
    intro q
    rw [q,zero_mul] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  have f (a c : ZMod n) (l : a^2-a*c+c^2=13) (r : 2*a^2-2*a*c-c^2= -1)
      (ok : test a c k=0) : D t k=1 := by
    obtain ⟨w,v,m,e⟩ := LucasBraid.roots
      (K:=AlgebraicClosure (ZMod n))
      (by
        rw [←Nat.cast_ofNat (R:=AlgebraicClosure (ZMod n)) (n:=2),Ne,CharP.cast_eq_zero_iff _ n]
        intro d
        have r2 : n=2 := (Nat.prime_dvd_prime_iff_eq hn (by decide)).mp d
        omega) (-1)
    let g := algebraMap (ZMod n) (AlgebraicClosure (ZMod n))
    have s := LucasRay.eval w v m e.symm (g a) (g c) k
    rw [←maptest,ok,map_zero,mul_zero] at s
    have u := coord w (by linear_combination w*e.symm-m) (g a) (g c) k
    have z := coord v (by linear_combination v*e.symm-m) (g a) (g c) k
    rw [mapPair] at u z
    rw [←u,←z] at s
    have d : g ((pair a c k).1+(pair a c k).2)=0 := by
      apply mul_left_cancel₀ (show 1+w≠0 by
        rw [show 1+w= -v by linear_combination e.symm]
        exact neg_ne_zero.mpr (right_ne_zero_of_mul_eq_one m))
      rw [mul_zero,map_add]
      linear_combination -s - g (pair a c k).2*m
    have b := factor a c t l r h k
    have q := g.injective (d.trans (map_zero g).symm)
    dsimp only at b
    rw [q,zero_mul] at b
    exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero k nz))
  have y := complete hn eq res
  unfold fixed at y
  split at y
  · exact f (-4) (-3) (by ring) (by ring) (by rwa [leftSeed])
  exact f (-1) 3 (by ring) (by ring) (by rwa [rightSeed])

theorem localOrder (pr : p.Prime) (dv : p ∣ n) (d : 6 ∣ n+1)
    (sr : Support R) (W : ZMod n) (ok : D W R=1) :
    letI : Fact p.Prime := ⟨pr⟩
    ∃ z : AlgebraicClosure (ZMod p), orderOf z=R*6 ∧ (orderOf z ∣ p-1 ∨ orderOf z ∣ p+1) := by
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have cp : n.Coprime 6 :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun u => no (u.trans (by decide))
  have three : (3:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=3),Ne,CharP.cast_eq_zero_iff E p]
    exact fun u => no (u.trans (by decide))
  obtain ⟨z,u,m,e⟩ := LucasBraid.roots two (g W)
  have a := congrArg g ok
  rw [LucasDelta.mapD,map_one,e,LucasBlend.eval m] at a
  exact ⟨z,LucasSmooth.sixth sr two three m a,sign m (by
    rw [←e];simp [g,←map_pow,ZMod.pow_card])⟩

theorem sound (sh : Profile n H) (six : 6 ∣ H) (hr : H ∣ R*6) (sr : Support R)
    (W : ZMod n) (ok : D W R=1) : n.Prime := by
  have d : 6 ∣ n+1 := by
    rw [sh.shape]
    exact dvd_add (six.trans (dvd_pow_self H (by decide))) (six.trans (dvd_pow_self H (by decide)))
  have a := sh.big
  have b := sh.shape
  have pr := Nat.minFac_prime (by nlinarith : n≠1)
  obtain ⟨z,r,e⟩ := localOrder pr (Nat.minFac_dvd n) d sr W ok
  rw [r] at e
  exact close sh pr (Nat.minFac_dvd n) (e.imp (hr.trans ·) (hr.trans ·))

theorem criterion (sh : Profile n H) (six : 6 ∣ H) (hr : H ∣ R*6)
    (rz : R*6 ∣ H^2) (res : n%13=11 ∨ n%13=6)
    (t : ZMod n) (h : 13*t= -1) :
    (n.Prime → D (D t (H^2/(R*6)*(H^2+1))) R=1) ∧
    (∀ W : ZMod n, D W R=1 → n.Prime) := by
  have sr : Support R := by
    refine ⟨Nat.pos_of_ne_zero (fun q => ?_),fun p hp d => ?_⟩
    · rw [q,zero_mul,zero_dvd_iff] at rz
      have := sh.big
      nlinarith
    · obtain ⟨a,b,e⟩ := sh.smooth
      have dv := hp.dvd_of_dvd_pow ((dvd_mul_of_dvd_left d 6).trans rz)
      rw [e] at dv
      exact (supported a b).2 p hp dv
  refine ⟨fun pr => ?_, sound sh six hr sr⟩
  rw [compose]
  apply hit pr _ res t h
  rw [sh.shape,show H^4+H^2=H^2*(H^2+1) by ring]
  calc
    _ = (R*6*(H^2/(R*6)))*(H^2+1) := by rw [Nat.mul_div_cancel' rz]
    _ = _ := by ring

end LucasSpan

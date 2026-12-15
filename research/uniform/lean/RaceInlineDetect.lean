import RaceInlineQuotient

/-! 从一个非零累积量固定一个素因子。任何使累积量归零的乘数在此处都为零。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace

variable {n p F H x a u : ℕ} {D : ZMod n} {U L : List ℕ}

def Kills (D : ZMod n) (dv : p ∣ n) :=
  ∀ z : ZMod n, D*z=0 → ZMod.castHom dv (ZMod p) z=0

theorem detect (pos : 0<n) (ne : D≠0) :
    ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n, Kills D dv := by
  let : NeZero n := ⟨pos.ne'⟩
  have nz : addOrderOf D ≠ 1 := by
    intro h
    have a := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf D ∣ 1 by rw [h])
    exact ne (by simpa using a)
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd nz
  have dv : p ∣ n := e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  refine ⟨p,hp,dv,?_⟩
  intro z hz
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,hz]))

theorem safe {dv : p ∣ n} (supp : Kills D dv) {v z : ZMod n}
    (part : v ∣ D) (ann : v*z=0) : ZMod.castHom dv (ZMod p) z=0 := by
  obtain ⟨t,rfl⟩ := part
  apply supp
  rw [mul_comm v,mul_assoc,ann,mul_zero]

theorem nonzero (hp : p.Prime) (dv : p ∣ n) (cp : u.Coprime n) : (u:ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro hu
  exact hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd hu dv)

theorem leftPass (hp : p.Prime) {dv : p ∣ n} (supp : Kills D dv) (cp : F.Coprime n)
    (top : (x:ZMod n)^F=1) (du : u ∣ F) (part : minus n F x u ∣ D) :
    ZMod.castHom dv (ZMod p) (minus n F x u)≠0 := by
  intro bad
  have he : (x:ZMod n)^(F/u*u)=1 := by rw [Nat.div_mul_cancel du,top]
  obtain ⟨z,ann,val⟩ := killMinus (ZMod.castHom dv (ZMod p)) he bad
  exact nonzero hp dv (cp.of_dvd_left du) (val.symm.trans (safe supp part ann))

theorem rightPass (hp : p.Prime) {dv : p ∣ n} (supp : Kills D dv) (cp : H.Coprime n)
    (top : (pair (a:ZMod n) H).1=2) (du : u ∣ H) (part : delta n H a u ∣ D) :
    ZMod.castHom dv (ZMod p) (delta n H a u)≠0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro bad
  have he : (pair (a:ZMod n) (H/u*u)).1=2 := by rw [Nat.div_mul_cancel du,top]
  obtain ⟨z,ann,val⟩ := killPlus (ZMod.castHom dv (ZMod p)) he bad
  exact pow_ne_zero 2 (nonzero hp dv (cp.of_dvd_left du)) (val.symm.trans (safe supp part ann))

end BitRace.OrbitEnd.Inline

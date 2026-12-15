import ForkWrong

/-! 固定点的非退化分量与单方向排除。 -/
namespace BitRace.ForkGate
open BitRace.Hidden BitRace.TwinTrace BitRace.GaussGate

theorem visible {n j : ℕ} (pos : 0<n) (cp : (j*(j+2)).Coprime n)
    (x : ZMod n) (ne : x≠2) (hit : D x (j+1)=x) :
    ∃ p, Nat.Prime p ∧ ∃ dv : p ∣ n, ZMod.castHom dv (ZMod p) x ≠ 2 := by
  let : NeZero n := ⟨pos.ne'⟩
  let t := x-2
  have nz : addOrderOf t ≠ 1 := by
    intro h
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf t ∣ 1 by rw [h])
    exact ne (sub_eq_zero.mp (by simpa using u : t=0))
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd nz
  have dv : p ∣ n := e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,dv,?_⟩
  let f := ZMod.castHom dv (ZMod p)
  intro bad
  have z := atTwo f bad (j+1)
  let a := slope x (j+1)-1
  have ann : t*a=0 := by
    change (x-2)*(slope x (j+1)-1)=0
    rw [mul_sub,←factor,hit,mul_one,sub_self]
  have zero : f a=0 := by
    rw [←ZMod.natCast_zmod_val a,map_natCast,ZMod.natCast_eq_zero_iff]
    exact e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,ann]))
  have pj : p ∣ j*(j+2) := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    change f (slope x (j+1)-1)=0 at zero
    rw [map_sub,z,map_one] at zero
    push_cast at zero ⊢
    linear_combination zero
  exact hp.not_dvd_one (by rw [←cp.gcd_eq_one]; exact Nat.dvd_gcd pj dv)

theorem simple {n p : ℕ} (large : 100000≤p) (form : n=128*p^2+416*p+319)
    (free : ¬319 ∣ n) (pp : p.Prime) (rp : (p+2).Prime)
    (x : ZMod n) (ne : x≠2) (hit : D x (p+1)=x) : n.Prime := by
  have shape : n+1=2*16*(p+2)*(4*(p+2)-3) := by
    rw [form,show 4*(p+2)-3=4*p+5 by omega];ring
  have odd : ¬2 ∣ n := by omega
  have pc : p.Coprime n := pp.coprime_iff_not_dvd.mpr (by
    intro d
    have e := Nat.dvd_sub d (dvd_mul_right p (128*p+416))
    rw [show n=p*(128*p+416)+319 by rw [form];ring,Nat.add_sub_cancel_left] at e
    have := Nat.le_of_dvd (by decide : 0<319) e
    omega)
  have rc : (p+2).Coprime n := rp.coprime_iff_not_dvd.mpr (by
    intro d
    have h : p+2 ∣ n+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact rp.not_dvd_one (by simpa using Nat.dvd_sub h d))
  obtain ⟨q,hq,d,u⟩ := visible (by omega : 0<n) (Nat.Coprime.mul_left pc rc) x ne hit
  have guard : ZMod.castHom d (ZMod q) (D x 1-2) ≠ 0 := by
    rw [D,map_sub,map_ofNat];exact sub_ne_zero.mpr u
  have s := residue hq d odd rp pp rfl (by simp : p=1*p^1) x hit guard
  have ro := pp.eq_two_or_odd
  exact finish rp (by omega) (by decide) (inside (by omega)) shape
    ⟨q,hq,d,s.resolve_right (noWrong large form free hq.one_lt d)⟩

end BitRace.ForkGate

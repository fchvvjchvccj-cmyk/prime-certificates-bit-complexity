import RaceDuo
/-! 只需要局部标记成立，所选坐标本身可以在该素因子处为零。 -/
namespace BitRace.Duo
variable {n : ℕ}

theorem support {ι : Type} [NeZero n] (L : List ι) (f : ι → ZMod n)
    (good : ι → ℕ → Prop)
    (guard : ∀ i ∈ L, ∀ r, Nat.Prime r → ∀ dv : r ∣ n, ¬good i r →
      ∃ h : ZMod n, f i*h=0 ∧ ZMod.castHom dv (ZMod r) h≠0)
    (ne : (L.map f).prod ≠ 0) :
    ∃ r : ℕ, Nat.Prime r ∧ r ∣ n ∧ ∀ i ∈ L, good i r := by
  let z := (L.map f).prod
  have nz : addOrderOf z ≠ 1 := by
    intro h
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf z ∣ 1 by rw [h])
    exact ne (by simpa using u : z=0)
  obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd nz
  have dv := d.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show n • z=0 by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  refine ⟨r,pr,dv,?_⟩
  intro i u
  by_contra bad
  obtain ⟨h,zero,vis⟩ := guard i u r pr dv bad
  apply vis
  rw [←ZMod.natCast_zmod_val h,map_natCast,ZMod.natCast_eq_zero_iff]
  apply d.trans
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  obtain ⟨a,eq⟩ := List.dvd_prod (List.mem_map_of_mem (f:=f) u)
  unfold z
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,eq,←mul_assoc,mul_comm h,zero,zero_mul]

theorem guardPower {B r : ℕ} (dv : r ∣ n) (h : B.Coprime n) (pos : 0<B)
    (x : ZMod n) (top : x^B=1) (bad : ZMod.castHom dv (ZMod r) x=1) (pr : r.Prime) :
    ∃ t : ZMod n, (x-1)*t=0 ∧ ZMod.castHom dv (ZMod r) t≠0 := by
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨c,hc⟩ := LucasIdeal.stable pos ((ZMod.isUnit_iff_coprime B n).mpr h)
    top (one_pow B : (1:ZMod n)^B=1)
  refine ⟨1-(x-1)*c,by linear_combination hc,?_⟩
  rw [map_sub,map_one,map_mul,map_sub,bad,map_one,sub_self,zero_mul,sub_zero]
  exact one_ne_zero

end BitRace.Duo

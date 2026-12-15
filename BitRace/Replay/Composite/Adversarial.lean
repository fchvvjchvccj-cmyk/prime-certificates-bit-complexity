import BitRace.Replay.Composite.Structure
import BitRace.Replay.Composite.Screen

namespace BitRace.Replay.Composite

variable {F D p u j x : ℕ}

/-- 将模 p 的生成元提升至模 p³。返回 E0a 的 ExactOrder 所需的全部条件。 -/
theorem cube_order (hp : p.Prime) (hf : 0 < F) (hd : 0 < D) (he : p = F*D+1) :
    ∃ y : ℕ, 0 < y ∧ y < p^3 ∧ y^F ≡ 1 [MOD p^3] ∧
      ∀ q ∈ F.primeFactors, (p^3).Coprime (y^(F/q)-1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units,show p-1 = F*D by omega] at hg
  let a := (g : ZMod p).val
  have ha : (a : ZMod p) = g := ZMod.natCast_zmod_val _
  have hc : p.Coprime a := hp.coprime_iff_not_dvd.mpr (by
    rw [← ZMod.natCast_eq_zero_iff, ha]; exact g.ne_zero)
  let y := a^(D*p^2) % (p^3)
  have hm : y ≡ a^(D*p^2) [MOD p^3] := Nat.mod_modEq _ _
  have h₁ : y^F ≡ 1 [MOD p^3] := by
    apply (hm.pow F).trans
    rw [← pow_mul, show D*p^2*F = (p^3).totient by
      rw [Nat.totient_prime_pow hp (by decide), show p-1 = F*D by omega]; ring]
    exact Nat.ModEq.pow_totient (hc.symm.pow_right 3)
  have hv : (y : ZMod p) = (g : ZMod p)^D := by
    have ht := hm.of_dvd (show p ∣ p^3 by exact dvd_pow_self _ (by decide))
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ha, pow_mul, sq, pow_mul,
      ZMod.pow_card, ZMod.pow_card] at ht
    exact ht
  have ho : orderOf (y : ZMod p) = F := by
    have hdv : D ∣ orderOf (g : ZMod p) := by rw [orderOf_units,hg]; exact dvd_mul_left _ _
    rw [hv, orderOf_pow_of_dvd hd.ne' hdv, orderOf_units,hg,Nat.mul_div_cancel _ hd]
  have hy : 0 < y := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.cast_zero] at hv
    exact (pow_ne_zero D g.ne_zero) hv.symm
  refine ⟨y,hy,Nat.mod_lt _ (pow_pos hp.pos _),h₁,fun q hq => Nat.Coprime.pow_left _ ?_⟩
  rw [hp.coprime_iff_not_dvd, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hy)]
  intro h
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
  have hdv := orderOf_dvd_of_pow_eq_one h.symm
  rw [ho] at hdv
  obtain ⟨hq,hqf,_⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hf hqf) hq.pos)
    (Nat.div_lt_self hf hq.one_lt) hdv

theorem cube_small (hp : p.Prime) (hf : 0 < F) (he : p = F*D+1)
    (hx : 0 < x) (hv : F*x+1 ∣ p^3) : D ≤ x := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hv
  have : 0 < F*x := Nat.mul_pos hf hx
  have h : 1 ≤ i := Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at hi; omega)
  have ht := Nat.pow_le_pow_right hp.pos h
  rw [pow_one, ← hi] at ht
  exact Nat.le_of_mul_le_mul_left (by omega) hf

/-- 任意固定进位表都可绕过。真分拆的和至少为 D²F+3D。 -/
theorem cube_miss (hp : p.Prime) (hf : 0 < F) (he : p = F*D+1)
    (hu : p^3 = F*u+1) (hj : j < D^2) : ¬ Hit F u j := by
  rintro ⟨ht,hr⟩
  obtain ⟨x,y,hx,hy,hs,hxy⟩ := roots_iff.mp hr
  have h₁ := Nat.mod_add_div (u-1) F
  have h₂ : (u-1)/F = x*y+j := by omega
  rw [h₂, mul_add] at h₁
  have eq : u = F*(x*y)+(x+y) := by
    have := Nat.mul_pos hf (Nat.mul_pos hx (hx.trans_le hy))
    omega
  have fac : p^3 = (F*x+1)*(F*y+1) := by rw [hu,eq]; ring
  have dx := cube_small hp hf he hx (show F*x+1 ∣ p^3 from ⟨_,fac⟩)
  have dy : p^2 ≤ F*y+1 := by
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show F*y+1 ∣ p^3 from ⟨_,fac.trans (mul_comm _ _)⟩)
    by_contra! h
    rw [hi] at h
    have hi' : i ≤ 1 := by
      by_contra! h'
      exact h.not_ge (Nat.pow_le_pow_right hp.pos h')
    have hl := Nat.pow_le_pow_right hp.pos hi'
    rw [pow_one, ← hi] at hl
    have hl' : F*x+1 ≤ p := (Nat.add_le_add_right (Nat.mul_le_mul_left F hy) 1).trans hl
    have hbad := Nat.mul_le_mul hl' hl
    rw [← fac, ← sq] at hbad
    exact (Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)).not_ge hbad
  have lo : F*D^2 < x+y := by
    have h : F*D^2 ≤ y := by
      apply Nat.le_of_mul_le_mul_left _ hf
      rw [he] at dy
      nlinarith
    omega
  have hi := Nat.mul_le_mul_left F (show j+1 ≤ D^2 from hj)
  rw [mul_add,mul_one] at hi
  have := Nat.mod_lt (u-1) hf
  omega

/-- 位数、轮筛模数、试除前缀和进位上限均可预先指定。 -/
theorem escape (m b C : ℕ) (hm₀ : 0 < m) :
    ∃ p F D u : ℕ, p.Prime ∧ p = F*D+1 ∧ 0 < F ∧ C < D ∧
      b < (p^3).size ∧ p^3 % 2 = 1 ∧ ¬ (p^3).Prime ∧ ¬ Screen.Block m (p^3) ∧
      p^3 = F*u+1 ∧ (∀ j ≤ C, ¬ Hit F u j) ∧
      (∀ x, 0 < x → x ≤ C → ¬ F*x+1 ∣ p^3) ∧
      (∃ y : ℕ, 0 < y ∧ y < p^3 ∧ y^F ≡ 1 [MOD p^3] ∧
        ∀ q ∈ F.primeFactors, (p^3).Coprime (y^(F/q)-1)) := by
  let D := 2*(C+1)
  have hd : C < D := by unfold D; omega
  have hd' : 0 < D := by omega
  obtain ⟨p,hp,hl,hm⟩ := Nat.exists_prime_gt_modEq_one (2^b+m+2) hd'.ne'
  have ht : 2 < p ∧ m < p := by
    generalize 2^b = w at hl
    omega
  obtain ⟨F,hf⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
  rw [mul_comm] at hf
  have he : p = F*D+1 := by omega
  have hf' : 0 < F := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at he; omega)
  have hlt := Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 3)
  rw [pow_one] at hlt
  have hn : p^3 % 2 = 1 := by
    rw [Nat.pow_mod, hp.eq_two_or_odd.resolve_left (by omega)]
  have hm' : ¬ Screen.Block m (p^3) := by
    rintro (h|⟨_,h⟩)
    · omega
    · exact h ((hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_left _)
  let u := D*(p^2+p+1)
  have hu : p^3 = F*u+1 := by unfold u; rw [he]; ring
  exact ⟨p,F,D,u,hp,he,hf',hd,Nat.lt_size.mpr (by omega),hn,
    Nat.Prime.not_prime_pow (by decide),hm',hu,
    fun j hj => cube_miss hp hf' he hu (by nlinarith),
    fun x hx hxc h => by have := cube_small hp hf' he hx h; omega,
    cube_order hp hf' hd' he⟩

end BitRace.Replay.Composite

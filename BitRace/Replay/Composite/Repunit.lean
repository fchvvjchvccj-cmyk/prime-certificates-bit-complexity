import BitRace.Replay.Composite.Alternating

namespace BitRace.Replay.Composite.Alternating

open BitRace.EF.Criterion

variable {p m : ℕ}

theorem residue (hp : 3 ≤ p) : R p%16 = 5 := by
  rw [show p = (p-2)+1+1 by omega,R,R]
  omega

theorem lower (hp : 3 ≤ p) : 2^p < R p := by
  have he : (2^p)^2 = 3*R p+1 := by rw [geom,← pow_mul,mul_comm p,pow_mul]; rfl
  have hl : 8 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  nlinarith

theorem power (hp : p.Prime) (hl : 5 ≤ p) :
    2*p ∣ R p-1 ∧ ∀ j : ℕ, (2^j)^(R p-1)%R p = 1 ∧
      orderOf ((2^j : ℕ) : ZMod (R p)) ∣ 2*p := by
  have ho := residue (by omega : 3 ≤ p)
  have hn : 1 < R p := by omega
  have hc : Nat.Coprime 4 p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hl)).symm
  have ht := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).mul_right 4
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),← geom] at ht
  have h : p ∣ 3*(R p-1) := by
    have := (Nat.modEq_iff_dvd' (show 1*4 ≤ 3*R p+1 by omega)).mp ht.symm
    rwa [show 3*R p+1-1*4 = 3*(R p-1) by omega] at this
  have hd := (hp.dvd_mul.mp h).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hv := ((hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm).mul_dvd_of_dvd_of_dvd
    (show 2 ∣ R p-1 by omega) hd
  refine ⟨hv,fun j => ?_⟩
  have he : (2^j)^(2*p) ≡ 1 [MOD R p] := by
    rw [← pow_mul,mul_comm j,pow_mul,pow_mul,show (2:ℕ)^2=4 by decide,← geom]
    have hh : 3*R p+1 ≡ 1 [MOD R p] := by simp [Nat.ModEq]
    simpa using hh.pow j
  have he' := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr he)
  have hr := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (he'.trans hv))
  rw [Nat.ModEq,Nat.mod_eq_of_lt hn] at hr
  exact ⟨hr,he'⟩

theorem avoid (m b : ℕ) [NeZero m] :
    ∃ p, Nat.Prime p ∧ b < p ∧ 5 ≤ p ∧ (R p).Coprime m := by
  obtain ⟨k,l,hl,hm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  have ht := Nat.odd_iff.mp hl
  have hc : Nat.Coprime 2 (3*l) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have h₄ : Nat.Coprime 4 (3*l) := hc.pow_left 2
  have hpos : 0 < (3*l).totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨p,hp,hb,he⟩ := Nat.exists_prime_gt_modEq_one (b+5) hpos.ne'
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ p by omega)).mp he.symm
  have hx : 4^p ≡ 1*4 [MOD 3*l] := by
    rw [show p = (3*l).totient*d+1 by omega,pow_succ,pow_mul]
    simpa using ((Nat.ModEq.pow_totient h₄).pow d).mul_right 4
  have h₁ := residue (show 3 ≤ p by omega)
  rw [← geom] at hx
  have hv := (Nat.modEq_iff_dvd' (show 1*4 ≤ 3*R p+1 by omega)).mp hx.symm
  rw [show 3*R p+1-1*4 = 3*(R p-1) by omega] at hv
  have h₂ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hv
  refine ⟨p,hp,by omega,by omega,?_⟩
  rw [hm,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right k,
    Nat.Coprime.of_dvd_right h₂ ((Nat.coprime_self_sub_right (by omega)).mpr (by simp))⟩

theorem escapes [NeZero m] (hp : 5 ≤ p) (hc : (R p).Coprime m) :
    Dyadic.blocked (Dyadic.guard m) (R p) = false ∧ Dyadic.factor (R p) = 4 ∧
    Dyadic.hit (R p) = false := by
  have hh := residue (show 3 ≤ p by omega)
  have hn : 100 < R p := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 4) hp
    rw [← geom p] at hl
    omega
  have ho : R p%2=1 := by omega
  have hs : ¬ Sparse.guard.blocks (R p) := by
    intro h
    obtain ⟨i,hi,he⟩ := (Sparse.recognize ho).mp (of_decide_eq_true h)
    unfold Late.N at he
    rw [show 3*i=3*i-3+3 by omega,pow_add] at he
    omega
  have hf : Dyadic.factor (R p) = 4 := Dyadic.unique (r := 1) (u := (R p-5)/8)
    ho (by omega) (by norm_num; omega)
  refine ⟨ShortWord.screened ho (by omega) hc hs,hf,?_⟩
  rw [Dyadic.hit,Radix.Pre.output,hf,ite_eq_left (by omega),Bool.eq_false_iff]
  intro hi
  have ht := Radix.hit_iff.mp (Digits.test_iff.mp hi)
  have hl : Radix.sumKey 4 ((R p-1)/4) ≤ 4 := by unfold Radix.sumKey; omega
  have hg : 5 ≤ Radix.prodKey 4 ((R p-1)/4) := by unfold Radix.prodKey; omega
  nlinarith [ht.1]

theorem fast [NeZero m] {k : ℕ} {V : Type}
    (B : Screen.Backend (Screen.join (Dyadic.guard m) filter) V)
    (e : Addr (Screen.State ((Screen.Reg m × Sparse.Phase) × Q) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (hp : 3 ≤ p) (c : Bits) :
    ((Screen.plan B).plan.machine e).ans (R p) c = (false,[]) ∧
    ((Screen.plan B).plan.machine e).v (R p) c = 2*(R p).size+2 :=
  Screen.blocked B e (by have := residue hp; omega)
    ((Screen.join_iff _ _ _).mpr (.inr (catches hp))) c

theorem order_bound (hp : 16 ≤ p) : (2*p)^3 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    nlinarith [Nat.mul_le_mul_right (p^2) hp,Nat.mul_le_mul_right p hp]

/-- 原字域的末字与整体平移后的首字选到同一底数。 -/
theorem boundary (m b : ℕ) [NeZero m] :
    ∃ p n a : ℕ, 16 ≤ p ∧ b < n.size ∧ n = R p ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (Dyadic.guard m) n = false ∧ Dyadic.hit n = false ∧
      a = 2^ShortWord.width n.size ∧ 1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧
      orderOf (a : ZMod n)^3 ≤ n ∧ filter.blocks n := by
  obtain ⟨p,hp,hb,hl,hc⟩ := avoid m (b+16)
  have hh := residue (show 3 ≤ p by omega)
  have hv := lower (show 3 ≤ p by omega)
  have hs : p < (R p).size := Nat.lt_size.mpr hv.le
  obtain ⟨hw,_,hm⟩ := escapes hl hc
  let w := ShortWord.width (R p).size
  have hw₀ : 0 < w := by unfold w ShortWord.width; omega
  have hw₁ : w < (R p).size-1 := by unfold w ShortWord.width; omega
  have hn : 2^w < R p := (Nat.pow_lt_pow_right (by decide : 1 < 2) hw₁).trans_le
    (Nat.lt_size.mp (by omega))
  have ⟨h₁,h₂⟩ := (power hp hl).2 w
  have ht := Nat.le_of_dvd (by omega : 0 < 2*p) h₂
  exact ⟨p,R p,2^w,by omega,by omega,rfl,by omega,composite (by omega),hw,hm,rfl,
    one_lt_pow₀ (by decide) hw₀.ne',hn,h₁,
    (Nat.pow_le_pow_left ht 3).trans ((order_bound (by omega : 16 ≤ p)).trans hv.le),
    catches (by omega)⟩

theorem dyadic_fast [NeZero m] {K k : ℕ} [NeZero K] {V : Type} [Fintype V]
    (B : Dyadic.Backend K (Screen.join (Dyadic.guard m) filter) V)
    (e : Addr (Dyadic.Core K ((Screen.Reg m × Sparse.Phase) × Q) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (hp : 3 ≤ p) (c : Bits) :
    ((Dyadic.plan B).plan.machine e).ans (R p) c = (false,[]) ∧
    ((Dyadic.plan B).plan.machine e).v (R p) c = Dyadic.setup K (R p)+3 := by
  have ho : R p%2 = 1 := by have := residue hp; omega
  have hv : (Screen.join (Dyadic.guard m) filter).blocks (R p) :=
    (Screen.join_iff _ _ _).mpr (.inr (catches hp))
  have ht : Dyadic.blocked (Screen.join (Dyadic.guard m) filter) (R p) = true := by
    simp [Dyadic.blocked,hv]
  rw [Dyadic.accept B e ho,Dyadic.clock B e ho,ht]
  simp

end BitRace.Replay.Composite.Alternating

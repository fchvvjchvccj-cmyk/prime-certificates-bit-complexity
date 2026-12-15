import RaceThirteenGrid

/-! 每个辅助根证明整个约数族的余类。两个隐藏阶必须在同一个素因子上取得。 -/
namespace BitRace.Thirteen
open BitRace.CubicGate.Actual.Parts
variable {n Q F c d p s : ℕ}

theorem auxiliary (odd : Odd c) (z : ZMod c) (neg : z^(2^s)= -1) (x : ℕ) (dv : x ∣ c) :
    x ≡ 1 [MOD 2^(s+1)] := by
  induction x using Nat.recOnMul with
  | zero => simp at dv;rw [dv] at odd;simp at odd
  | one => exact Nat.ModEq.refl _
  | mul a b u v =>
    simpa using (u ((dvd_mul_right ..).trans dv)).mul (v ((dvd_mul_left ..).trans dv))
  | prime r pr =>
    have : Fact r.Prime := ⟨pr⟩
    let y := ZMod.castHom dv (ZMod r) z
    have yh : y^(2^s)= -1 := by
      simpa only [map_pow,map_neg,map_one,y] using congrArg (ZMod.castHom dv (ZMod r)) neg
    have nn : (-1:ZMod r) ≠ 1 := by
      intro eq
      have two : ((2:ℕ):ZMod r)=0 := by push_cast;linear_combination -eq
      have rd := (ZMod.natCast_eq_zero_iff _ _).mp two
      have dg : 2 ∣ c := ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp rd) ▸ dv
      exact odd.not_two_dvd_nat dg
    have top : y^(2^(s+1))=1 := by rw [pow_succ,pow_mul,yh];ring
    have yy : y≠0 := by intro h;rw [h,zero_pow (by positivity)] at top;exact zero_ne_one top
    have dr : 2^(s+1) ∣ orderOf y := by
      apply forceTwo (t:=0) (by simp)
        (orderOf_dvd_of_pow_eq_one top)
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
      intro he
      exact nn (yh.symm.trans (orderOf_dvd_iff_pow_eq_one.mp he))
    exact ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr
      (dr.trans (ZMod.orderOf_dvd_card_sub_one yy))).symm

theorem twoBlocks {R : Type*} [CommRing R] {x : R}
    (pos : 0<Q) (top : x^Q=1) (fd : F ∣ orderOf x)
    (mass : F*(c*d) ∣ Q) (u : ¬orderOf x ∣ Q/c) (v : ¬orderOf x ∣ Q/d)
    (fr : x^p=x ∨ x^p=x^n) :
    ∃ i j : ℕ, (1 < i ∧ i ∣ c) ∧ (1 < j ∧ j ∣ d) ∧
      F*i*j ∣ orderOf x ∧ (p ≡ 1 [MOD F*i*j] ∨ p ≡ n [MOD F*i*j]) := by
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one top
  have full := (dvd_mul_left (c*d) F).trans mass
  have pk := Nat.pos_of_mul_pos_left (hk ▸ pos : 0<orderOf x*k)
  refine ⟨_,_,extra pos hk ((dvd_mul_right c d).trans full) u,
    extra pos hk ((dvd_mul_left d c).trans full) v,?_⟩
  have pd : F*rem c k*rem d k ∣ orderOf x := by
    obtain ⟨a,ha⟩ := fd
    have hp := Nat.pos_of_dvd_of_pos ((dvd_mul_right F _).trans mass) pos
    rw [ha] at hk ⊢
    rw [hk,mul_assoc F a k] at mass
    rw [mul_assoc]
    apply Nat.mul_dvd_mul_left
    apply dvd_trans (submul c d pk)
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right (c*d) pk)
    rw [restore,Nat.dvd_gcd_mul_iff_dvd_mul,mul_comm k]
    exact Nat.dvd_of_mul_dvd_mul_left hp mass
  have unit : IsUnit x := by
    refine .of_mul_eq_one (x^(Q-1)) ?_
    rw [←pow_succ',Nat.sub_add_cancel pos,top]
  have cmp (i j : ℕ) (le : i≤j) (eq : x^i=x^j) : i ≡ j [MOD orderOf x] := by
    apply (Nat.modEq_iff_dvd' le).mpr
    apply orderOf_dvd_of_pow_eq_one
    apply (unit.pow i).mul_right_inj.mp
    rw [←pow_add,Nat.add_sub_of_le le,mul_one,eq]
  have step (j : ℕ) (eq : x^p=x^j) : p ≡ j [MOD F*rem c k*rem d k] := by
    apply Nat.ModEq.of_dvd pd
    rcases le_total p j with l|l
    · exact cmp _ _ l eq
    · exact (cmp _ _ l eq.symm).symm
  exact ⟨pd,fr.imp (fun h => step 1 (by rwa [pow_one])) (step n)⟩

theorem gate {R : Type*} [CommRing R] {x : R} {P H B : ℕ}
    (ph : P=2*H) (pp : 4≤P)
    (main : n=1+3*P*c) (split : n+1=2*d)
    (cn : c ≡ 1 [MOD 2*P])
    (cc : ∀ i : ℕ, 1 < i → i ∣ c → i ≡ 1 [MOD 2*P] ∧ B ≤ i)
    (dd : ∀ j : ℕ, 1 < j → j ∣ d → j ≡ 1 [MOD H])
    (cap : 9*n≤2*P^5*(P+1)^2) (bound : 3*n≤P^4*B^2)
    (pr : p.Prime) (pn : p ∣ n)
    (pos : 0<Q) (top : x^Q=1) (fd : 2*P ∣ orderOf x)
    (cop : n.Coprime Q) (mass : 2*P*(c*d) ∣ Q)
    (u : ¬orderOf x ∣ Q/c) (v : ¬orderOf x ∣ Q/d)
    (fr : x^p=x ∨ x^p=x^n) : n.Prime := by
  obtain ⟨i,j,⟨hi,ic⟩,⟨hj,jd⟩,di,one⟩ := twoBlocks pos top fd mass u v fr
  obtain ⟨ei,bi⟩ := cc i hi ic
  have fj := dd j hj jd
  have big : H<j := by
    have := Nat.le_of_dvd (show 0<j-1 by omega) ((Nat.modEq_iff_dvd' hj.le).mp fj.symm)
    omega
  have base : n ≡ 1 [MOD P*i] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    obtain ⟨k,hk⟩ := ic
    rw [main,hk,Nat.add_sub_cancel_left]
    exact ⟨3*k,by ring⟩
  exact conclude ph pp main cn ei fj bi big (jd.trans (by rw [split];exact dvd_mul_left _ _))
    cap bound pr pn (cop.of_dvd_right (di.trans (orderOf_dvd_of_pow_eq_one top))) base one
end BitRace.Thirteen

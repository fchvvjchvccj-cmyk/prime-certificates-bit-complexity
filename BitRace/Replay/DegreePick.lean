import BitRace.Replay.DegreeBase

/-! Every partial degree compatible with the Frobenius factor
size can be realized by a monic factor, on a prime input. -/
namespace BitRace.PowerClass.Degree
open Polynomial Finset
variable {p h k : ℕ} [Fact p.Prime]

theorem portion (u : p.Coprime h) (hi : 0 < h)
    {P : (ZMod p)[X]} (mon : P.Monic) (dv : P ∣ cyclotomic h (ZMod p))
    (fit : k*period p h ≤ P.natDegree) :
    ∃ Q : (ZMod p)[X], Q.Monic ∧ Q ∣ P ∧ Q.natDegree=k*period p h := by
  induction k generalizing P with
  | zero => exact ⟨1,monic_one,one_dvd _,by simp⟩
  | succ k ih =>
    have pos := live hi u
    rw [Nat.succ_mul] at fit ⊢
    have non : ¬IsUnit P := by
      intro e
      rw [natDegree_eq_zero_of_isUnit e] at fit
      omega
    obtain ⟨V,vm,irr,div⟩ := exists_monic_irreducible_factor P non
    have d := natDegree_of_dvd_cyclotomic_of_irreducible
      (show Fintype.card (ZMod p)=p^1 by simp) u (div.trans dv) irr
    have size : V.natDegree=period p h := by rw [unit_period u,d];simp
    obtain ⟨R,eq⟩ := div
    rw [eq] at mon dv fit ⊢
    have rm := vm.of_mul_monic_left mon
    rw [vm.natDegree_mul rm,size] at fit
    obtain ⟨W,wm,sub,ws⟩ := ih rm ((dvd_mul_left R V).trans dv) (by omega)
    exact ⟨V*W,vm.mul wm,mul_dvd_mul_left V sub,by rw [vm.natDegree_mul wm,size,ws,add_comm]⟩

omit [Fact p.Prime] in
theorem count (u : p.Coprime h) (hi : 0 < h) :
    h.totient=Lower.index p h * period p h := by
  rw [Lower.index,Nat.div_mul_cancel ((returns hi u).mpr (Nat.ModEq.pow_totient u))]

theorem any_degree (u : p.Coprime h) (hi : 0 < h) (le : k ≤ Lower.index p h) :
    ∃ P Q : (ZMod p)[X], P.Monic ∧ Q.Monic ∧ P*Q=cyclotomic h (ZMod p) ∧
      P.natDegree=k*period p h := by
  have cm := cyclotomic.monic h (ZMod p)
  have fits : k * period p h ≤ (cyclotomic h (ZMod p)).natDegree := by
    rw [natDegree_cyclotomic,count u hi]
    exact Nat.mul_le_mul_right _ le
  obtain ⟨P,mon,⟨Q,eq⟩,size⟩ := portion u hi cm (dvd_refl _) fits
  rw [eq] at cm
  exact ⟨P,Q,mon,mon.of_mul_monic_left cm,eq.symm,size⟩

omit [Fact p.Prime] in
theorem valid_index (u : p.Coprime h) (hi : 0 < h) (ok : k.Coprime (Lower.index p h)) :
    Nat.gcd (k*period p h) h.totient = period p h := by
  rw [count u hi,Nat.gcd_mul_right,ok.gcd_eq_one]
  simp

end BitRace.PowerClass.Degree

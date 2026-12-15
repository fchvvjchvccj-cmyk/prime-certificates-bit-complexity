import tools.e3.FactorClose

/-! 漏筛后的任何素因子至少为 2(size(b)+2)b+1。这个界包含第一个未检查的候选。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def floor (b : ℕ) := 2*((b.size+2)*b)+1

theorem hit_ones (b : ℕ) : rejects (ones b) ↔ refuses b := by
  rw [rejects,size_ones,ite_eq_left rfl]

theorem prime_shape {p : ℕ} (hp : p.Prime) (hb : b.Prime) (big : 2 < b) (dv : p ∣ ones b) :
    ∃ k, 1 ≤ k ∧ p=2*(k*b)+1 := by
  have cp := Nat.Coprime.of_dvd_right dv (Nat.coprime_two_left.mpr (odd_ones hb.pos))
  have ord (j : ℕ) : orderOf (2 : ZMod p) ∣ j ↔ 2^j ≡ 1 [MOD p] := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one]
  have a := (ord (p-1)).mpr (Nat.ModEq.pow_card_sub_one_eq_one hp cp)
  have c := (ord b).mpr ((period_ones b).of_dvd dv)
  have eq : orderOf (2 : ZMod p) = b := by
    rcases (Nat.dvd_prime hb).mp c with one|e
    · have h := (ord 1).mp (by rw [one])
      rw [pow_one] at h
      exact (hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp h.symm)).elim
    · exact e
  rw [eq] at a
  have tw : 2 ∣ p-1 := by
    have := Nat.odd_iff.mp (Nat.coprime_two_left.mp cp)
    omega
  have mul := (Nat.coprime_two_left.mpr (hb.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd tw a
  obtain ⟨k,hk⟩ := mul
  rw [mul_assoc,mul_comm b k] at hk
  have := hp.one_lt
  refine ⟨k,?_,by omega⟩
  by_contra! bad
  rw [show k=0 by omega,zero_mul] at hk;omega

theorem prime_floor {p : ℕ} (big : 8 ≤ b) (miss : ¬ refuses b)
    (hp : p.Prime) (dv : p ∣ ones b) : floor b ≤ p := by
  have hb : b.Prime := not_not.mp (fun h => miss (.inl h))
  obtain ⟨k,pos,e⟩ := prime_shape hp hb (by omega) dv
  have low := Nat.lt_size.mpr (show 2^3 ≤ b by omega)
  have le : b.size+2 ≤ k := by
    by_contra! fail
    apply miss
    exact .inr ⟨by unfold width;omega,k,pos,by omega,by rw [← e];exact dv⟩
  unfold floor
  have := Nat.mul_le_mul_right b le
  omega

theorem coprime_below (big : 8 ≤ b) (miss : ¬ refuses b)
    (pos : 0 < n) (lim : n < floor b) : n.Coprime (ones b) := by
  apply Nat.coprime_of_dvd
  intro p hp dv pn
  exact lim.not_ge ((prime_floor big miss hp pn).trans (Nat.le_of_dvd pos dv))

end BitRace.Replay.Composite.FactorGate

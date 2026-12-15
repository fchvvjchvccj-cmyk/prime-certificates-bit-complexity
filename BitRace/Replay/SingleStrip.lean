import RaceStripCriterion
import BitRace.Replay.Composite.Power

/-! 欧几里得筛的单个素因子接口。前驱侧仅需一次已认证素数幂阶见证，
    后继侧仍需真实的符号证据。允许两个模数共享因子。 -/

namespace BitRace.PlusTrace.EuclidStrip.Single

open EF.Criterion PlusTrace.Cross

variable {n F G d e q r u y : ℕ}

theorem cofactor (hn : F ∣ n+1) (hg : G ∣ n-1)
    (heq : n = d*e) (hd : 1 < d) (he : 1 < e)
    (right : F ∣ d-1 ∨ F ∣ d+1) (left : G ∣ d-1) : Divisor (Nat.lcm F G) n := by
  rcases right with h|h
  · exact ⟨d,e,hd,he,heq,Nat.lcm_dvd h left⟩
  have sign : F ∣ e-1 := by
    have ha := (Nat.modEq_zero_iff_dvd.mpr h).mul_right e
    rw [add_mul,one_mul,zero_mul] at ha
    rw [heq] at hn
    have hb := Nat.modEq_zero_iff_dvd.mpr hn
    exact (Nat.modEq_iff_dvd' he.le).mp
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (d*e)) (hb.trans ha.symm))
  have back : G ∣ e-1 := by
    have ha := ((Nat.modEq_iff_dvd' hd.le).mpr left).mul_right e
    rw [one_mul,← heq] at ha
    have hn' : 1 ≤ n := by rw [heq]; exact Nat.mul_pos (by omega) (by omega)
    exact (Nat.modEq_iff_dvd' he.le).mp (((Nat.modEq_iff_dvd' hn').mpr hg).trans ha.symm)
  exact ⟨e,d,he,hd,heq.trans (mul_comm _ _),Nat.lcm_dvd sign back⟩

/-- 只需同一素因子满足前驱和后继两条余类。 -/
theorem one (hf : 0 < F) (hg : 0 < G) (hn : F ∣ n+1) (hu : G ∣ n-1)
    (pair : ∃ d : ℕ, d.Prime ∧ d ∣ n ∧ (F ∣ d-1 ∨ F ∣ d+1) ∧ G ∣ d-1)
    (pos : 0 < n) (hw : n < (Nat.lcm F G)^3) :
    sieve (Nat.lcm F G) n = false ↔ n.Prime := by
  apply criterion (Nat.lcm_pos hf hg) hw
  intro bad
  obtain ⟨d,prime,⟨e,eq⟩,right,left⟩ := pair
  have he : 1 < e := by
    by_contra! le
    have ne : 0 < e := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < d*e)
    rw [show e=1 by omega,mul_one] at eq
    exact bad (eq ▸ prime)
  exact cofactor hn hu eq prime.one_lt he right left

theorem power (hf : 0 < F) (hn : F ∣ n+1) (ho : Odd n)
    (right : RightRule n F) (hq : q.Prime) (hu : n = q^(r+1)*u+1)
    (hit : PowerWitness n q r y) (hw : n < (Nat.lcm F (q^(r+1)))^3) :
    sieve (Nat.lcm F (q^(r+1))) n = false ↔ n.Prime := by
  obtain ⟨d,hd,dv,ord⟩ := visible_order hq hu hit
  have gt : 2 < d := lt_of_le_of_ne hd.two_le
    (fun eq => ho.not_two_dvd_nat (eq.symm ▸ dv))
  apply one hf (pow_pos hq.pos _) hn
  · rw [hu,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  · exact ⟨d,hd,dv,right d hd gt dv,ord⟩
  · omega
  · exact hw

theorem disjoint (hf : 0 < F) (hn : F ∣ n+1) (ho : Odd n)
    (right : RightRule n F) (hq : q.Prime) (cop : F.Coprime q)
    (hu : n = q^(r+1)*u+1) (hit : PowerWitness n q r y)
    (hw : n < (F*q^(r+1))^3) :
    sieve (F*q^(r+1)) n = false ↔ n.Prime := by
  rw [← (cop.pow_right (r+1)).lcm_eq_mul] at hw ⊢
  exact power hf hn ho right hq hu hit hw

end BitRace.PlusTrace.EuclidStrip.Single

import LucasJoint

/-! 可命中两种观察的无界合数族，防止误将局部证据当作全局素性。 -/
namespace BitRace.EF.Criterion.LucasJoint
open LucasSweep (Full)
open LucasEnds
variable {K : ℕ}

def sample (K : ℕ) := 475+(2^K)^8

theorem residues {t : ℕ} (eq : K=9*t+4) :
    sample K % 7 = 3 ∧ sample K % 19 = 6 ∧ sample K % 17 = 0 ∧ sample K % 10 = 1 := by
  have h : sample K = 475+2^32*(2^72)^t := by
    rw [sample,← pow_mul,eq,show (9*t+4)*8=32+72*t by ring,pow_add,pow_mul]
  rw [h]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod _ t,show 2^72%7=1 by decide,one_pow]; decide
  · rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod _ t,show 2^72%19=1 by decide,one_pow]; decide
  · rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod _ t,show 2^72%17=1 by decide,one_pow]; decide
  · have aux : ∀ i : ℕ, (2^32*(2^72)^i)%10 = 6 := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [pow_succ _ i,← mul_assoc,Nat.mul_mod,ih]; decide
    rw [Nat.add_mod,aux]

theorem window (hk : 13 ≤ K) : (sample K).size = 8*K+1 ∧ sample K < (2^K)^9 := by
  have small : 475 < 2^K := lt_of_lt_of_le (by decide : 475 < 2^13)
    (Nat.pow_le_pow_right (by decide) hk)
  have big : 475 < (2^K)^8 := small.trans_le (Nat.le_self_pow (by decide) _)
  have h : (2^K)^8 = 2^(8*K) := by rw [← pow_mul,mul_comm]
  have lo : 8*K < (sample K).size := Nat.lt_size.mpr (by unfold sample;rw [← h];omega)
  have hi : (sample K).size ≤ 8*K+1 := Nat.size_le.mpr (by
    unfold sample; rw [pow_succ _ (8*K),← h];omega)
  exact ⟨by omega,(Nat.lt_size_self _).trans_le (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem composite {t : ℕ} (eq : K=9*t+4) : ¬ (sample K).Prime := by
  have dvd := Nat.dvd_iff_mod_eq_zero.mpr (residues eq).2.2.1
  intro hp
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp dvd
  unfold sample at this
  omega

set_option maxHeartbeats 500000 in
theorem hit {t : ℕ} (d : Full K) (w : Mont.Ext K) (hk : 13 ≤ K) (eq : K=9*t+4) (x : ℕ) :
    bothOK (memory d w (sample K) x) = true ∧ ¬ (sample K).Prime := by
  obtain ⟨s,r,_,u⟩ := residues eq
  have small : 475 < 2^K := lt_of_lt_of_le (by decide : 475 < 2^13)
    (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨family d w (a := 1) (b := 5) small (by norm_num;omega)
    (by norm_num [sample]) (window hk).2 (by unfold sample;omega) ?_ ?_ ?_ ?_ x,composite eq⟩
  · rw [Nat.Coprime,Nat.gcd_rec,u];decide
  · rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,r];decide
  · rw [r];decide
  · rw [extra,decide_eq_true_eq,s,r];decide

theorem instance_size : (sample 16384).size = 131073 := (window (by decide : 13 ≤ 16384)).1

end BitRace.EF.Criterion.LucasJoint

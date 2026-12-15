import BitRace.Replay.TowerOnes
import BitRace.Replay.SkewCover

/-! 全一输入同时避开两族整数递推与整张三幂入口表。 -/
namespace BitRace.Tower
open BitRace.Frame.Factor.Half BitRace.Frame.Factor.Half.Skewed

variable {m q k K : ℕ}

theorem separated {a : ℕ} (ha : 4≤a) (ev : 2 ∣ a) (hq : q.Prime)
    (dv : q^k ∣ 2*((a-1)*(a+1))) : q^k ≤ a+1 := by
  by_cases eq : q=2
  · subst q
    have cp : Nat.Coprime 2 ((a-1)*(a+1)) := Nat.Coprime.mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    have t := Nat.le_of_dvd (by decide : 0<2) ((cp.pow_left k).dvd_of_dvd_mul_right dv)
    omega
  have no : ¬q ∣ 2 := by
    intro h
    exact eq ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)
  have d := ((hq.coprime_iff_not_dvd.mpr no).pow_left k).dvd_of_dvd_mul_left dv
  by_cases l : q ∣ a-1
  · have r : ¬q ∣ a+1 := by
      intro p
      exact no (by simpa only [show a+1-(a-1)=2 by omega] using Nat.dvd_sub p l)
    have t := Nat.le_of_dvd (by omega : 0<a-1)
      (((hq.coprime_iff_not_dvd.mpr r).pow_left k).dvd_of_dvd_mul_right d)
    omega
  exact Nat.le_of_dvd (by omega) (((hq.coprime_iff_not_dvd.mpr l).pow_left k).dvd_of_dvd_mul_left d)

theorem thin_all (hm : 2 ≤ m) (hq : q.Prime) :
    (q^count (2^(2*m+1)-1) q)^2 ≤ 2^(2*m+1)-1-1 := by
  have ha : 4≤2^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have ev : 2 ∣ 2^m := dvd_pow_self _ (by omega)
  have eq : 2^(2*m+1)-1-1 = 2*((2^m-1)*(2^m+1)) := by
    rw [pow_succ,mul_comm 2 m,pow_mul,Nat.sub_sub]
    apply Nat.sub_eq_of_eq_add
    nlinarith [congrArg (fun t => t*(2^m+1)) (Nat.sub_add_cancel (by omega : 1≤2^m))]
  have hn : 1<2^(2*m+1)-1 := by
    have : 8≤2^(2*m+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤2*m+1)
    omega
  have dv : q^count (2^(2*m+1)-1) q ∣ 2^(2*m+1)-1-1 := ⟨_,(spec hq hn).1⟩
  rw [eq] at dv ⊢
  refine (Nat.pow_le_pow_left (separated ha ev hq dv) 2).trans ?_
  nlinarith [congrArg (fun t => t*(2^m+1)) (Nat.sub_add_cancel (by omega : 1≤2^m))]

theorem joint_miss (hm : 2 ≤ m) (hk : 16384≤K) :
    (∀ q : ℕ, q.Prime → q ≤ 2^21 →
      lead K (2^(2*m+1)-1) q ≤ rest (2^(2*m+1)-1) q) ∧
    (∀ h, ¬Offered (2^(2*m+1)-1) h) := by
  have : 8≤2^(2*m+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤2*m+1)
  exact ⟨fun _ hq sm => fallback hk hq sm (by omega) (thin_all hm hq),
    fun _ => ones (by omega)⟩

end BitRace.Tower

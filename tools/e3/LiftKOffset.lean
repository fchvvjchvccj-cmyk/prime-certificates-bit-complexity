import RecoverGrid
import tools.e3.LiftKRoot
namespace BitRace.LiftK
open Finset
set_option exponentiation.threshold 180000
set_option maxHeartbeats 2600000

theorem offset {C P k x U B a d : ℕ} {z g : ℤ} {q v : ℕ → ℤ}
    (dv : 1+P*k ∣ C) (center : (C:ℤ) ∣ 1+P*g-P*z)
    (sub : g=k+(x:ℤ)) (lo : B≤1+P*k) (hi : x≤U)
    (shift : (∑ i ∈ range (d+1), q i*(x:ℤ)^i) =
      ∑ i ∈ range (d+1), v i*((x:ℤ)-z)^i)
    (factor : ∀ i ≤ d, (C:ℤ)^(a-i) ∣ v i)
    (height : (∑ i ∈ range (d+1), |q i| * (U:ℤ)^i) < (B:ℤ)^a) :
    (∑ i ∈ range (d+1), q i*(x:ℤ)^i) = 0 := by
  let e := 1+P*k
  have r : (e:ℤ) ∣ 1+P*g-P*z := (show (e:ℤ) ∣ C by exact_mod_cast dv).trans center
  have f : (e:ℤ) ∣ (x:ℤ)-z := by
    obtain ⟨h,hh⟩ := r
    refine ⟨(x:ℤ)-z+k-k*h,?_⟩
    unfold e at *
    push_cast at *
    rw [sub] at hh
    linear_combination -(k:ℤ)*hh
  have w : (e:ℤ)^a ∣ ∑ i ∈ range (d+1), q i*(x:ℤ)^i := by
    rw [shift]; exact Recover.localPower dv f factor
  have wt : |∑ i ∈ range (d+1), q i*(x:ℤ)^i| < (e:ℤ)^a := by
    apply lt_of_le_of_lt _ (height.trans_le (by unfold e;gcongr))
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    simp only [abs_mul,abs_pow,Int.abs_natCast]
    gcongr
  by_contra bad
  have u := Int.le_of_dvd (abs_pos.mpr bad) (show (e:ℤ)^a ∣ |∑ i ∈ range (d+1), q i*(x:ℤ)^i| by
    rcases le_total 0 (∑ i ∈ range (d+1), q i*(x:ℤ)^i) with m|m
    · rwa [abs_of_nonneg m]
    rwa [abs_of_nonpos m,dvd_neg])
  exact wt.not_ge u

theorem height {P C B U : ℕ} (pp : 2^192 ≤ P) (cp : C^32 ≤ P^161)
    (bp : P^87 ≤ (2*B)^64) (up : U^64 ≤ 2^64*P^20) :
    33^33*2^528*C^90*U^1056 < B^594 := by
  have pos : 0<P := by omega
  have b : 0<B := by by_contra! e;rw [show B=0 by omega] at bp;simp at bp;omega
  have h : C^64 ≤ P^322 := by
    rw [show 64=32*2 by decide,show 322=161*2 by decide,pow_mul,pow_mul];gcongr
  have tiny : 2^2345<P^24 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left pp 24)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have eq : (33^33*2^528*C^90*U^1056)^64 < (B^594)^64 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(2^594:ℕ)^64)
    calc
      _ ≤ (2^594*(2^695*C^90*U^1056))^64 := by
        rw [mul_pow (2^594)];gcongr;exact (by decide : 33^33*2^528 ≤ (2:ℕ)^695)
      _ = (2^1289)^64*(C^64)^90*(U^64)^1056 := by ring
      _ ≤ (2^1289)^64*(P^322)^90*(2^64*P^20)^1056 := by gcongr
      _ = (2^2345)^64*P^50100 := by ring
      _ < (P^24)^64*P^50100 := by gcongr
      _ ≤ (P^87)^594 := by
        rw [← pow_mul,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right pos (by decide)
      _ ≤ ((2*B)^64)^594 := by gcongr
      _ = _ := by ring
  exact lt_of_not_ge fun v => eq.not_ge (Nat.pow_le_pow_left v _)
end BitRace.LiftK

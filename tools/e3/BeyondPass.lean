import tools.e3.BeyondWheel

/-! 基础筛和所有给定位长模数补筛都实际漏过。同一个输入通过底数二的强测试。 -/
namespace BitRace.Replay.Composite.ShapeTest.Beyond

open Stride Early
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop.Growing
variable {n p m b r s x h k : ℕ}


theorem pretend (k : ℕ) :
    ∃ u j : ℕ, Odd u ∧ number k-1=u*2^j ∧ 2^u ≡ 1 [MOD number k] := by
  have pos : 0 < width k := by have := growth k;omega
  refine ⟨2^(width k)+1,width k,?_,?_,?_⟩
  · obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e,pow_succ'];exact ⟨_,rfl⟩
  · rw [number,expands,Nat.add_sub_cancel,mul_comm]
  · obtain ⟨u,e⟩ := total k
    rw [e,pow_mul,← one pos 3]
    have cyc : (2^(width k)-1)*rep (width k) 3+1 ≡ 1 [MOD number k] := by
      unfold number
      simp [Nat.ModEq,Nat.add_mod]
    simpa using cyc.pow u

theorem mimic (k : ℕ) (hk : 8 ≤ 3^k) : allow .first (width k-1) 2 := by
  have z : Rad ∣ base k := pow_dvd_pow 2 hk
  have z2 := z.trans (dvd_pow_self (base k) (by decide : 2 ≠ 0))
  have e : coeff k ≡ 1 [MOD Rad] := by
    have := sum k
    unfold Nat.ModEq Rad at *
    omega
  have eq : width k ≡ 3^k [MOD Rad] := by simpa [width] using e.mul_left (3^k)
  have hi := growth k
  have tagEq : (tag (width k-1)).1 = (tag (3^k-1)).1 := by
    apply Fin.ext
    change (width k-1)%Rad = (3^k-1)%Rad
    unfold Nat.ModEq Rad at *
    omega
  change orbit (tag 2) _ = true
  rw [tagEq]
  exact orbit_ok (by decide) (by decide) (Nat.sub_add_cancel (by omega : 1 ≤ 3^k))

theorem misses (hk : 8 ≤ 3^k) (hm : 0 < m) (le : m+1 ≤ 3^(k+1))
    (cop : (m+1).Coprime 6) : ¬ combinedHit m (number k) := by
  rintro (old|⟨on,_⟩)
  · rw [raw_eq,exact_iff,goal,closed,expand] at old
    rcases old with ⟨_,_,bad⟩|⟨_,bad⟩
    · have := growth k
      simp [origin,greater] at bad
      omega
    · exact bad (mimic k hk)
  · rw [raw_eq] at on
    have bad := ((condition m _).mp on).2.2
    rw [← raw_eq] at bad
    exact avoids_length k (by omega) le cop bad

theorem digits (k : ℕ) (hk : 8 ≤ 3^k) : (number k).size.size ≤ 3^(k+1) := by
  have dbl (u : ℕ) (hu : 8 ≤ u) : 2*u < 2^u := by
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ];omega
  apply Nat.size_le.mpr
  have big : 2*3^k < base k := dbl _ hk
  have low : 0 < 2*3^k := by omega
  have cap : coeff k < base k^2 := by have := sum k;omega
  have e := Nat.mul_lt_mul_of_pos_left cap low
  have f := Nat.mul_lt_mul_of_pos_right big (by unfold base;positivity : 0 < base k^2)
  rw [bits,width,← mul_assoc,pow_succ,pow_mul,← base,pow_succ, mul_comm (base k ^ 2)]
  omega

end BitRace.Replay.Composite.ShapeTest.Beyond

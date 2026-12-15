import BitRace.ExactRace
import BitRace.Replay.MeanPrice

/-! The success rate may be chosen small when choosing the fixed
block width. For an already fixed width it cannot tend to zero. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

theorem rate_floor (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (gen : ((J.core hk hm).tree p).Pays p.size) :
    3/2*tax K < ((J.core hk hm).tree p).mass := by
  let t := (J.core hk hm).tree p
  have lo : 0 < (p.size:ℚ) := by exact_mod_cast (by omega : 0 < p.size)
  have kq : 16384 ≤ (K:ℚ) := by exact_mod_cast hk
  have bound : tax K ≤ 1 := by
    unfold tax
    rw [div_le_iff₀ (by linarith : 0 < 2*(K:ℚ))]
    linarith
  have pos : 0 ≤ tax K := by unfold tax;positivity
  have u : 3*(CM.U p.size:ℚ) ≤ 2*(p.size:ℚ)^2 + 24*p.size :=
    by exact_mod_cast CM.U_upper p.size
  have bill := tax_lower hk (hm.trans big)
  have must : (fixed K p.size:ℚ) < CM.U p.size*t.mass := by
    have he := (J.exact_retry hk hm hp big).mp gen
    have ne : 0 ≤ ∑ z ∈ t.leaves, weight z * J.charged p z :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (EF.weight_pos _).le (Nat.cast_nonneg _)
    change (fixed K p.size:ℚ) + (∑ z ∈ t.leaves, weight z * J.charged p z)
      + (CM.U p.size:ℚ)*(t.bad.sum weight) < CM.U p.size at he
    rw [Tree.bad_mass] at he
    linarith
  have up : 3/2*tax K*(CM.U p.size:ℚ) ≤ fixed K p.size := by
    have st := mul_le_mul_of_nonneg_right u pos
    have short := mul_le_mul_of_nonneg_right bound lo.le
    linarith
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (CM.U p.size))
  exact up.trans_lt (by rwa [mul_comm])

end BitRace.Dispatch.Job

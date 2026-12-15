import BitRace.ExactRace

/-! A fully charged alternative to the high-order coverage condition.
A small constant fraction of successes can suffice when unsuccessful
attempts are substantially cheaper. -/
namespace BitRace.Dispatch.Job

open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

/-- Weighted success rate on the complete sampler, including words
rejected by the guard. There is no conditioning on reaching the tail. -/
def Frequent (hk : 16384 ≤ K) (hm : 8*K ≤ M) (r p : ℕ) :=
  1 ≤ ((r:ℚ)+1) * ((J.core hk hm).tree p).mass

def Limits (p s f : ℕ) :=
  ∀ z, reached K M p z →
    (J.yes p z = true → J.steps p z ≤ s) ∧
    (J.yes p z = false → J.steps p z ≤ f)

theorem frequency_iff (hk : 16384 ≤ K) (hm : 8*K ≤ M) (r p : ℕ) :
    J.Frequent hk hm r p ↔
      2^WordScan.width p.size ≤ (r+1)*((J.core hk hm).tree p).good.card := by
  let t := (J.core hk hm).tree p
  let w := WordScan.width p.size
  have h : t.mass = t.good.card / (2:ℚ)^w := by
    calc
      _ = ∑ _z ∈ t.good, 1/(2:ℚ)^w := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [weight,((J.core hk hm).leaf p z).mp (Finset.mem_filter.mp hz).1]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
  change (1 ≤ ((r:ℚ)+1)*t.mass) ↔ 2^w ≤ (r+1)*t.good.card
  rw [h,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem by_frequency {s f r : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (hits : J.Frequent hk hm r p)
    (price : J.Limits p s f)
    (room : fixed K p.size + s + r*(fixed K p.size+f) < CM.U p.size) :
    ((J.core hk hm).tree p).Pays p.size := by
  let t := (J.core hk hm).tree p
  let H := fixed K p.size
  have ho := no_even_prime hp (by omega)
  have enough : 1 ≤ ((r:ℚ)+1)*t.mass := hits
  refine Tree.pays_of_bounds (s := ((H+s : ℕ) : ℚ)) (f := ((H+f : ℕ) : ℚ)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hz
    have len := ((J.core hk hm).leaf p z).mp mem
    obtain ⟨hit,ok⟩ := (J.core_yes hk hm big len).mp (((J.core hk hm).spec p z len).2.symm.trans yes)
    apply Nat.cast_le.mpr
    rw [J.exact_cost hk hm big ho len,charged,ite_eq_right (by simp [hit.2.2.2])]
    exact Nat.add_le_add_left ((price z hit).1 ok) _
  · intro z hz
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hz
    have len := ((J.core hk hm).leaf p z).mp mem
    apply Nat.cast_le.mpr
    rw [J.exact_cost hk hm big ho len,charged]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    next passed =>
      have hit : reached K M p z := ⟨big,ho,len,Bool.eq_false_iff.mpr passed⟩
      apply (price z hit).2
      apply Bool.eq_false_iff.mpr
      intro h
      exact no (((J.core hk hm).spec p z len).2.trans ((J.core_yes hk hm big len).mpr ⟨hit,h⟩))
  · have lower : 1-t.mass ≤ r*t.mass := by linarith
    have mass : 0 < t.mass := pos_of_mul_pos_right (by linarith : 0 < ((r:ℚ)+1)*t.mass)
      (by positivity)
    have slack : (r:ℚ)*((H+f : ℕ):ℚ) < CM.U p.size - ((H+s:ℕ):ℚ) := by
      rw [lt_sub_iff_add_lt',add_comm]
      change H+s+r*(H+f) < CM.U p.size at room
      exact_mod_cast (show r*(H+f)+(H+s)<CM.U p.size by omega)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg _))
    rw [mul_comm (r:ℚ) t.mass, mul_assoc]
    exact mul_lt_mul_of_pos_left slack mass

end BitRace.Dispatch.Job

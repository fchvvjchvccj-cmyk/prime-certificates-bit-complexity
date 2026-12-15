import BitRace.Replay.OctantTrial
import BitRace.CutRace

/-! 可在前筛前后给出失败上界。只须在选定的一类字上实现加法网格。 -/
namespace BitRace.Octant.Trial

open BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Finset
open AffineBox

variable {S : Type} {K M n p : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} (T : Trial e hk f M S)

theorem account_guard (hp : p.Prime) (hb : 2048 ≤ p.size) (big : M ≤ p.size)
    {k : ℕ} (budget : 24*k ≤ 2^WordScan.width p.size)
    (bound : ∀ B : Finset Bits, (∀ z ∈ B, reached K M p z) →
      (∀ z ∈ B, pick f p z = true) → (∀ z ∈ B, T.yes p z = false) →
      2*k*B.card < 2^WordScan.width p.size) : T.Risk p k := by
  intro D len picked bad
  let P (z : Bits) := Frame.reject K p (Marked.base z) = true
  let A := D.filter P
  let B := D.filter fun z => ¬ P z
  have small : A.card ≤ 12 :=
    guard_count hp hb (fun z h => len z (mem_filter.mp h).1) (K := K)
      (fun _ h => (mem_filter.mp h).2)
  have hit (z) (h : z ∈ B) : reached K M p z := by
    obtain ⟨hz,clear⟩ := mem_filter.mp h
    exact ⟨big,Job.no_even_prime hp hb,len z hz,Bool.eq_false_iff.mpr clear⟩
  have lim := bound B hit (fun z h => picked z (mem_filter.mp h).1)
    (fun z h => Bool.eq_false_iff.mpr fun y => bad z (mem_filter.mp h).1 ⟨hit z h,y⟩)
  have add : A.card+B.card = D.card := card_filter_add_card_filter_not P
  have lo := Nat.mul_le_mul_left k small
  rw [← add,mul_add]
  rw [mul_assoc] at lim
  omega

theorem box_risk (hp : p.Prime) (hb : 2048 ≤ p.size) (big : M ≤ p.size)
    (cover : ∀ z, reached K M p z → pick f p z = true →
      Cut.reject p (Marked.base z) (radix K p) (side p.size) = false → T.yes p z = true) :
    T.Risk p (2*p.size) := by
  have lg := log_small _ hb
  have many : 48*p.size ≤ 2^(p.size/32) := by
    refine le_trans (b := 2^(p.size.size+6)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add]
    have := Nat.lt_size_self p.size
    omega
  have up := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show p.size/32 ≤ WordScan.width p.size by unfold WordScan.width;omega)
  apply account_guard T hp hb big (by omega)
  intro B hit sel bad
  have stop (z) (h : z ∈ B) : Cut.reject p (Marked.base z) (radix K p) (side p.size) = true :=
    Bool.eq_true_of_not_eq_false fun no => Bool.false_ne_true
      ((bad z h).symm.trans (cover z (hit z h) (sel z h) no))
  have count := Cut.few_stops hb (unit_radix hp hb K) (D := B)
    (fun z h => (hit z h).2.2.1) stop
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*(2*p.size) ≤ 2^(p.size/32))) count

def Box := ∀ n z, reached K M n z → pick f n z = true →
  T.yes n z = sizeTest n (Marked.base z) (radix K n)

theorem box_safe (ok : T.Box) : T.Safe :=
  fun n z hit sel yes => checked ((ok n z hit sel).symm.trans yes)

theorem box_hit (hp : p.Prime) (hb : 2048 ≤ p.size) (big : M ≤ p.size) (ok : T.Box) :
    T.Risk p (2*p.size) := by
  apply T.box_risk hp hb big
  intro z hit sel pass
  rw [ok p z hit sel]
  exact Bool.eq_true_of_not_eq_false fun fail =>
    Bool.false_ne_true (pass.symm.trans ((Cut.prime_guard hp hb K).mpr fail))

end BitRace.Octant.Trial

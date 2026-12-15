import BitRace.Replay.SharedExists

/-! The seed count only pays for primes. Bound the number of
product rows by the input cube divided by the bit length of b. -/
namespace BitRace.ShortSeeds.Shared
open Finset BitRace.Relations
variable {n b F : ℕ}

theorem primes (n : ℕ) :
    n.size.size * (seeds n).card ≤ 2*n.size.size*n.size+2*(n.size^2/12) := by
  let r := n.size.size
  let H := n.size^2/12
  let low := (seeds n).filter fun p => p < 2^r
  let high := (seeds n).filter fun p => ¬ p < 2^r
  have count : low.card+high.card = (seeds n).card :=
    card_filter_add_card_filter_not (fun p => p < 2^r)
  have lo : low.card ≤ 2*n.size := by
    have sub : low ⊆ range (2^r) := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have k := (card_le_card sub).trans_eq (card_range _)
    by_cases nz : 0 < n.size
    · have pos : 0 < r := Nat.size_pos.mpr nz
      have h := Nat.mul_le_mul_left 2 (Nat.lt_size.mp (by omega : r-1 < n.size.size))
      rw [← pow_succ',Nat.sub_add_cancel pos] at h
      exact k.trans h
    · have zero : n.size = 0 := by omega
      have h : low = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨pr,le⟩ := EF.Criterion.Smooth.mem_pool.mp (mem_filter.mp hp).1
        rw [EF.Criterion.Smooth.cutoff,zero] at le
        have := pr.two_le
        omega
      rw [h,card_empty]
      omega
  have big : 2^(r*high.card) ≤ 4^H := by
    refine le_trans ?_ (primorial_le_four_pow H)
    rw [pow_mul,← prod_const]
    calc
      _ ≤ ∏ p ∈ high, p := prod_le_prod fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ seeds n, p := by
        apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        exact fun _ hp _ => (EF.Criterion.Smooth.mem_pool.mp hp).1.one_lt.le
      _ = _ := rfl
  rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at big
  change r * (seeds n).card ≤ 2*r*n.size+2*H
  rw [← count,mul_add]
  exact Nat.add_le_add ((Nat.mul_le_mul_left r lo).trans_eq (by ring)) big

theorem small_log (hb : 131072 ≤ b) : 256*b.size ≤ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b < 262144
    · have hi : b.size ≤ 18 := Nat.size_le.mpr h
      omega
    have lo := ih (b/2) (by omega) (by omega)
    have eq := EF.Criterion.Binary.half_size (e := b) (by omega)
    rw [eq,mul_add,mul_one]
    omega

theorem count_bound (hb : 131072 ≤ n.size) (lt : F < n) (l : ℕ → ℕ) :
    n.size.size * Fintype.card (Relations.Task n.size (goals n F l)) ≤ n.size^3 := by
  let r := n.size.size
  let b := n.size
  have low : 131072 ≤ b := hb
  have log : 256*r ≤ b := small_log hb
  have f : F.primeFactors.card ≤ b :=
    EF.Criterion.factor_count (lt.trans (Nat.lt_size_self _))
  have div : 12*(b^2/12) ≤ b^2 := Nat.mul_div_le _ _
  have pow : 6*(r*((seeds n).card+F.primeFactors.card+1)) ≤ b^2+18*r*b+6*r := by
    have bound : r*(seeds n).card ≤ 2*r*b+2*(b^2/12) := primes n
    nlinarith only [bound,div,Nat.mul_le_mul_left r f]
  have top : 16*(r*(F.primeFactors.card+(seeds n).card+1)) ≤ 3*b^2 := by
    nlinarith only [pow,log,low,Nat.mul_le_mul_right b log,
      Nat.mul_le_mul_right b low]
  refine (Nat.mul_le_mul_left _ (count n F l)).trans ?_
  change r*(6+(F.primeFactors.card+(seeds n).card+1)*((b+1)*5)) ≤ b^3
  nlinarith only [top,Nat.mul_le_mul_right b top,log,low,
    Nat.mul_le_mul_right b low,Nat.mul_le_mul_right (b^2) low]

end BitRace.ShortSeeds.Shared

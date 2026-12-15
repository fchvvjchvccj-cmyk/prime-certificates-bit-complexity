import LucasReach
import LucasSix

/-! 六列首次越界状态的精确容量。仅讨论从合法初态开始的第一次去程。 -/
namespace BitRace.EF.Criterion.LucasEntry
open Sweep MulDigit LucasSweep LucasReach
open LucasSix (six Six)
variable {K : ℕ} (d : Codec K)

private theorem addHigh (m x n a b : ℕ) :
    ready d m (x+(2^K)^m*a) (n+(2^K)^m*b) = ready d m x n := by
  induction m generalizing x n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',mul_assoc,mul_assoc (2^K) ((2^K)^m) b,ready,ready,
      Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_div_left _ _ (by positivity),ih]
    simp [digit,Nat.add_mul_mod_self_left]

private theorem initial (m u x n : ℕ) : (ready d (m+u) x n).take m = ready d m x n := by
  induction m generalizing x n with
  | zero => rfl
  | succ m ih => rw [Nat.succ_add,ready,ready,List.take_succ_cons,ih]

def entry (x n : ℕ) := state (six K) d (ready d 9 x n)

private theorem eraseHigh (x n a b : ℕ) :
    entry d (x+(2^K)^6*a) (n+(2^K)^6*b) = entry d x n := by
  unfold entry state
  simp only [initial d 6 3,addHigh]

abbrev Code (K : ℕ) := Fin ((2^K)^6) × Fin (2^(K*6-1))

def expand (z : Code K) := entry d z.1.val (2*z.2.val+1)

theorem half (hk : 5 ≤ K) : (2^K)^6 = 2*2^(K*6-1) := by
  rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (by omega)]

theorem compress (hk : 5 ≤ K) (x n : ℕ) (odd : Odd n) :
    ∃ z : Code K, expand d z = entry d x n := by
  let c := (2^K)^6
  have hc : 0 < c := by unfold c;positivity
  have eq : c = 2*2^(K*6-1) := half hk
  have lo := Nat.mod_lt n hc
  have par := Nat.odd_iff.mp odd
  have e := Nat.mod_add_div n c
  have ev : 2 ∣ c*(n/c) := dvd_mul_of_dvd_left ⟨_,eq⟩ _
  have h : 2*((n%c)/2)+1 = n%c := by omega
  refine ⟨(⟨x%c,Nat.mod_lt x hc⟩,⟨(n%c)/2,by omega⟩),?_⟩
  change entry d (x%c) (2*((n%c)/2)+1) = _
  rw [h,← eraseHigh d (x%c) (n%c) (x/c) (n/c)]
  exact congrArg₂ (entry d) (Nat.mod_add_div x c) e

/-- 精确计算所有奇模数在首次越过第六列时的状态数。下界仅需合法输入。 -/
theorem count (hk : 5 ≤ K) :
    (Set.range (expand d)).ncard = 2^(12*K-1) := by
  classical
  let D := 2^(K*2-1)
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hD : (2^K)^2 = 2*D := by
    unfold D
    rw [← pow_mul,← pow_succ',Nat.sub_add_cancel (by omega)]
  have hk' : 4 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ K)
  have hr : 4*((2^K)^6*(D+1)) ≤ (2^K)^9 := by
    rw [show (9:ℕ)=6+2+1 by decide,pow_succ _ (6+2),pow_add,hD]
    exact le_trans (by linarith only [Nat.mul_le_mul_left ((2^K)^6) hd] :
      4*((2^K)^6*(D+1)) ≤ (2^K)^6*(2*D)*4) (Nat.mul_le_mul_left _ hk')
  have hw : (2^K)^9 ≤ 4*2^K*((2^K)^6*D) := by
    rw [show (9:ℕ)=6+2+1 by decide,pow_succ _ (6+2),pow_add,hD]
    linarith only [Nat.zero_le ((2^K)^6*D*2^K)]
  obtain ⟨e⟩ := MulDigit.codec_exists K
  obtain ⟨f,hf,hj⟩ := reachable (six K) d e (N := 9) (show 6 ≤ 9 by decide) (by decide) hd (half hk) hr hw
  let g : Code K → Set.range (expand d) := fun z =>
    ⟨entry d (f z).1 (f z).2,compress d hk _ _ (hf z).1⟩
  have inj : Function.Injective g := fun _ _ eq => hj (congrArg Subtype.val eq)
  have sz : Nat.card (Code K) = 2^(12*K-1) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,← pow_add,show K*6+(K*6-1)=12*K-1 by omega]
  rw [← sz,Set.ncard]
  exact le_antisymm (Nat.card_le_card_of_surjective (Set.rangeFactorization (expand d)) Set.rangeFactorization_surjective)
    (Nat.card_le_card_of_injective g inj)

end BitRace.EF.Criterion.LucasEntry

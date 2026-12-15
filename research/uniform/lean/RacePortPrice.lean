import RacePortRoom

/-! 费用从不同入口分别计到验证停机。重试只在成功集合非空时解释。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

theorem prices :
    pairCost 32 3+2=5017 ∧ cost 32 3 true+2=4722 ∧
    pairCost 16384 9+2=18137869 ∧ cost 16384 9 true+2=17695482 ∧
    131072+4+payload 16384 9=17384169 ∧
    512*(131072+4+payload 16384 9)≤131072^2 ∧
    BitRace.path 80 [42] ∧ BitRace.bill 80 [42] 1=3360 ∧ BitRace.bill 80 [42] 0=3280 := by
  unfold BitRace.path BitRace.edges
  decide +kernel

theorem outerBound (K N n : ℕ) (W : Recipe) (A : Pick) (c : Bits) :
    bill K N W A n c≤pairCost K N+2 := by
  have h : K*N≤ span K N := Nat.mul_le_mul_right _ (by unfold LucasSweep.bits;omega)
  have := min_le_right n.size (K*N)
  cases c with
  | nil => simp [bill]
  | cons bit c =>
    simp only [bill,clock,delay,pairCost,payload,fee]
    split <;> omega

theorem window {K b : ℕ} (hk : 16384≤K) (hb : 8*K≤b) :
    let N := (b+K+1)/K
    512*(pairCost K N+2)≤b^2 := by
  let M := (b+K+1)/K
  have hm : 9≤M := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr (by omega)
  have h₀ : M*K≤b+K+1 := Nat.div_mul_le_self _ _
  have hs := Nat.pow_le_pow_left (show 4*(M*K)≤5*b by omega) 2
  have cap := Nat.mul_le_mul_right (b^2) hk
  have sub : 4*(span K M+1)≤2*K*M^2 := by
    unfold span LucasSweep.bits
    have hl := Nat.mul_le_mul_right M hk
    have ht := Nat.mul_le_mul_left (K*M) hm
    nlinarith only [hl,ht,hm]
  have sum : pairCost K M+2≤18*K*M^2 := by
    have h := Stream.bound (by omega : 17≤K) (by omega : 0<M)
    unfold pairCost fee
    linarith only [h,sub]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<K)
  change K*(512*(pairCost K M+2))≤K*b^2
  nlinarith only [hs,Nat.mul_le_mul_left K sum,cap,sq_nonneg b]

def limit (K N : ℕ) := pairCost K N+2

theorem meanBound {i : ℕ} (j : Replay.Addr (Ctrl K N) ≃ Fin (i+1))
    (h : ((unitPair d N W A j).ok n).Nonempty) :
    (unitPair d N W A j).G n ≤ 2*(limit K N:ℚ) := by
  let m := unitPair d N W A j
  obtain ⟨z,hz⟩ := h
  have e : BitRace.weight z=1/2 := by
    have h₁ : z ∈ words := (Finset.mem_filter.mp hz).1
    simp only [words,Finset.mem_insert,Finset.mem_singleton] at h₁
    rcases h₁ with rfl|rfl <;> norm_num [BitRace.weight]
  have den : 1/2 ≤ (m.ok n).sum BitRace.weight := by
    rw [←e]
    exact Finset.single_le_sum (f:=BitRace.weight) (fun t _ => by unfold BitRace.weight;positivity) hz
  have num : (m.Z n).sum (fun z => BitRace.weight z * (m.g n z:ℚ)) ≤ (limit K N:ℚ) := by
    calc
      _ ≤ (m.Z n).sum (fun z => BitRace.weight z * (limit K N:ℚ)) := by
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (by unfold BitRace.weight;positivity)
        exact_mod_cast outerBound K N n W A t
      _ = _ := by rw [←Finset.sum_mul,show m.Z n=words from rfl,coins.1,one_mul]
  change m.G n ≤ _
  rw [Machines.G,div_le_iff₀ (by linarith : 0<(m.ok n).sum BitRace.weight)]
  exact num.trans (by nlinarith [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α:=ℚ) (limit K N))])
end
end Entry
end BitRace.OrbitEnd.Feed.Port

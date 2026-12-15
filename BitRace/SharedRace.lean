import BitRace.Replay.SharedSize

/-! One finite set of goals, one terminal, and one product gcd.
A large collection of full-width coordinates cannot be passed as
extra inputs or materialized for free. -/
namespace BitRace.ShortSeeds.Shared
open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep

variable {n p K M : ℕ} {S : Type} {e : Lane K ≃ EF.Criterion.Sweep.Column (MulDigit.width K)}
  {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

theorem seed_count (hb : 131072 ≤ n.size) : 8*n.size ≤ (seeds n).card := by
  let H := EF.Criterion.Smooth.cutoff n.size
  obtain ⟨eight,_,max,_⟩ := Fourth.Scale.digit_control hb (H := H) rfl rfl
  have pop : H ≤ H.size*((seeds n).card+1) := EF.Criterion.Smooth.population eight
  have lo : n.size^2 < 12*(H+1) := by unfold H EF.Criterion.Smooth.cutoff;omega
  by_contra! bad
  have up := Nat.mul_le_mul max (show (seeds n).card+1 ≤ 8*n.size by omega)
  nlinarith only [lo,pop,up,hb]

theorem indices_distinct {F : ℕ} {l : ℕ → ℕ} {x : Labels n F l}
    (pass : check n F l x = true) : Set.InjOn l (seeds n) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Finset.filter_eq_self] at pass
  intro a ha b hb eq
  exact (pass.2 a ha).2.2.symm.trans ((congrArg (read x) eq).trans (pass.2 b hb).2.2)

theorem expensive (hb : 131072 ≤ n.size) {t : ℕ}
    (price : (seeds n).card*n.size ≤ t) : CM.U n.size+2*n.size < t := by
  have many := Nat.mul_le_mul_right n.size (seed_count hb)
  have hi := CM.U_upper n.size
  have b := Nat.mul_le_mul_right n.size hb
  nlinarith only [many,hi,b,price,hb]

def Found (n : ℕ) := ∃ F l, ∃ x : Labels n F l, check n F l x = true

theorem found_iff (hb : 131072 ≤ n.size) : n.Prime ↔ Found n := by
  constructor
  · intro hp
    have lo := hp.one_lt
    have big : n ≤ (n-1)^4 := by
      have two : 2 ≤ n-1 := by
        by_contra! no
        have : n.size ≤ 2 := Nat.size_le.mpr (by omega)
        omega
      have h := Nat.mul_le_mul_left (n-1) two
      rw [← pow_two] at h
      exact (show n ≤ (n-1)^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
    exact ⟨n-1,available hp hb (dvd_refl _) big⟩
  · rintro ⟨_,_,_,ok⟩
    exact checked hb ok

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (Dispatch.high K n z → Found n → B.yes n z = true)

theorem bridge (large : 131072 ≤ M) (ok : Implements B) : Fourth.Implements B := by
  intro n z hit picked
  have hb := large.trans hit.1
  rw [← Fourth.found_iff hb,found_iff hb]
  exact ok n z hit picked

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  Fourth.frozen B large big (bridge B (by omega) ok) time e3

end BitRace.ShortSeeds.Shared

import BitRace.Replay.BriefClean
import BitRace.Replay.BriefFraction
import BitRace.Replay.BriefTransfer
import BitRace.Replay.BriefPrice
import BitRace.Replay.LogBalance
import BitRace.Replay.ThinCount

/-! Instantiate the partner's finite-control sampler at zero
additional grid coins. There is exactly one genuine input coin.
The two possible marked words are 19 and 27. -/
namespace BitRace.Brief
open Replay Focus Focus.Sample EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M n p b : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (keep K) M (Sample.width 0) S)

theorem one (b : ℕ) : Sample.width 0 b = 1 := by simp [Sample.width,amount]

theorem fits (hk : 16384 ≤ K) (hm : 8*K ≤ M) :
    Focus.Fits (keep K) M (Sample.width 0) := by
  intro b hb
  rw [one]
  exact ⟨Nat.zero_le _,by omega⟩

theorem marks : Marked.base [false] = 19 ∧ Marked.base [true] = 27 := by decide +kernel

theorem budget (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    2*generated 0 K b + 16*b^2/25 < CM.V b := by
  have saved := (Sample.saved (by decide : 0 ≤ 32) hk hb).2
  have v := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  omega

theorem due (hk : 16384 ≤ K) (hm : 8*K ≤ M) (large : M ≤ n.size)
    (cap : Cap T n (16*n.size^2/25)) : T.Due (fee 0) n 0 := by
  intro z hit
  have time := cap z hit
  have bound := budget hk (hm.trans large)
  unfold generated common at bound
  rw [one] at bound
  change fee 0 n.size + Engine.pack K n.size (Sample.width 0 n.size) + T.steps n z + 1 ≤ _
  rw [one]
  omega

theorem generator (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (ok : All T p) (cap : Cap T p (16*p.size^2/25)) :
    ((Sample.plan T hk hm (fits hk hm)).tree p).Pays p.size := by
  have room := (budget hk (hm.trans big)).trans_le (CM.V_le_U p.size)
  exact Brief.paid (schedule T hk hm (fits hk hm)) hp (by omega) big (one _) ok cap room

theorem frozen [Fintype S] {c : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : T.Safe)
    (complete : ∀ p : ℕ, p.Prime → M ≤ p.size → All T p)
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (fee 0) n c) : D3.Frozen := by
  apply (schedule T hk hm (fits hk hm)).assemble (a := 0)
    (Sample.lengths (by decide)) (Sample.rent (by decide) hk hm) safe _ _ e3
  · exact fun p hp hb => generator T hk hm hp hb (complete p hp hb) (limit p hp hb)
  · exact fun p hp hb => due T hk hm hb (limit p hp hb)

theorem using_atoms [Fintype S] {c : ℕ} (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ ShortSeeds.Atoms.Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (fee 0) n c) : D3.Frozen := by
  apply frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact (ShortSeeds.Atoms.exactness (by have := hit.1;omega : 131072 ≤ n.size)).mpr
      ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((ShortSeeds.Atoms.exactness (by omega)).mp hp)

private theorem combine_fee {C K b w v g : ℕ} (h : Sample.common C K b = v)
    (e : Sample.width C b = w) (j : v+w=g) : Sample.generated C K b = g := by
  rw [Sample.generated,h,e,j]

theorem tiny_words :
    Sample.width 0 (2^17) = 1 ∧ Sample.width 1 (2^17) = 343 ∧
      Sample.generated 0 16384 (2^17) = 158328379 ∧
      Sample.generated 1 16384 (2^17) = 158329747 := by
  have a0 : Sample.common 0 16384 (2^17) = 158328378 := by
    rw [Sample.on_power]
    norm_num [Sample.paidGrid,Sample.amount]
  have a1 : Sample.common 1 16384 (2^17) = 158329404 := by
    rw [Sample.on_power]
    norm_num [Sample.paidGrid,Sample.amount]
  have w0 : Sample.width 0 (2^17) = 1 := one _
  have w1 : Sample.width 1 (2^17) = 343 :=
    (Sample.word_on_power 1 17).trans (by norm_num [Sample.amount])
  exact ⟨w0,w1,combine_fee (g := 158328379) a0 w0 (by decide),
    combine_fee (g := 158329747) a1 w1 (by decide)⟩

end BitRace.Brief

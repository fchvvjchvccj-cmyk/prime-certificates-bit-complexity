import BitRace.Replay.ScalarRate

/-! Only one field value per orbit test is required. Generation of
the values and the original two-stack deadlines remain explicit. -/
namespace BitRace.PowerClass.Scalar
open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {K M a c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)

theorem loss_bound {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size) (hi : M ≤ p.size)
    (service : ∀ z : Bits, Active K M p z → Ready p (Marked.base z) → T.yes p z = true) :
    T.Good p (2*p.size) := by
  intro D len no
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (loss (K := K) hp hb hi len ?_)) (allowance hb)
  exact fun z hz hit => no z hz ⟨hit.1,service z hit.1 hit.2⟩

theorem frozen [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → Found n (Marked.base z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size →
      ∀ z, Active K M p z → Ready p (Marked.base z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Sample.frozen T (by decide) (by decide) (show 0 ≤ 18 by decide) hk hm _ _ e2 e3
  · exact fun n z hit yes => sound (reliable n z hit yes)
  · exact fun p hp hi => loss_bound T hp (by omega) hi (service p hp hi)

theorem solve [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ Found n (Marked.base z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply frozen T hk hm (fun n z hit => (answer n z hit).mp) _ e2 e3
  exact fun p hp hi z hit good => (answer p z hit).mpr (found hp (by omega) good)

end BitRace.PowerClass.Scalar

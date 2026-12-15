import BitRace.Replay.CharacterChain

/-! The power-free sign alternatives use the same scaled marker,
restored frame, bad-word bound and strict cost contracts. -/
namespace BitRace.PowerClass.Sign
open Replay Focus Scalar Scalar.Triangular EF.Criterion EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep
variable {K M a c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)

theorem frozen [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → Sign.Found n (seed K n z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size →
      ∀ z, Active K M p z → Ready p (seed K p z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Sample.frozen T (by decide) (by decide) (show 0 ≤ 18 by decide) hk hm _ _ e2 e3
  · exact fun n z hit yes => Sign.sound (reliable n z hit yes)
  · exact fun p hp hi => Triangular.good T hp (by omega) hi (service p hp hi)

theorem solve [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ Sign.Found n (seed K n z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Sign.frozen T hk hm (fun n z hit => (answer n z hit).mp) _ e2 e3
  exact fun p hp hi z hit ready' => (answer p z hit).mpr (Sign.supply hp (by omega) ready')

end BitRace.PowerClass.Sign

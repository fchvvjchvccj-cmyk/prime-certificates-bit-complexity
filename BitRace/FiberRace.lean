import BitRace.Replay.SeedScaleWide
import BitRace.Replay.SeedStructure

/-! Both previous certificate formats accept the new, smaller seed
bound. All timing conditions still refer to the original marked frame. -/
namespace BitRace.ShortSeeds.Fiber

open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {n p K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

theorem criterion (hb : 2048 ≤ n.size) :
    n.Prime ↔ n.sqrt^2 ≠ n ∧ Rich n (cutoff n.size) := by
  have hn : 1 < n := by
    by_contra! le
    have hi : n.size ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  have ht := (smaller hb).trans (seed_size hb).2
  obtain ⟨le,lo,many,hs,enough,span,room⟩ := parameters hb
  refine ⟨fun hp => ⟨((ShortSeeds.criterion hb).mp hp).1,rich_of_prime hp ht⟩,?_⟩
  rintro ⟨ns,rich⟩
  exact prime hn ns (Offset.layout hb).2.2 le lo many hs enough span room rich

theorem verified {I : Type} [Fintype I] [DecidableEq I] {x : Option I → ℕ}
    {E : I → Offset.Ratio.Row I} {i : I} {v : I → ℤ}
    (hb : 2048 ≤ n.size) (ok : test n (cutoff n.size) x E i v = true) :
    n.Prime := (criterion hb).mpr (packet ok).2

theorem table (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : Table.Label n (cutoff n.size) l, Table.check n (cutoff n.size) l x = true := by
  refine ⟨fun hp => Table.exists_table hp ((smaller hb).trans (seed_size hb).2),?_⟩
  rintro ⟨_,_,yes⟩
  exact (criterion hb).mpr (Table.correct yes).2

def Found (n : ℕ) : Prop :=
  (∃ l, ∃ x : Table.Label n (cutoff n.size) l, Table.check n (cutoff n.size) l x = true) ∨
  (∃ m : ℕ, ∃ x : Option (Fin m) → ℕ, ∃ E : Fin m → Offset.Ratio.Row (Fin m),
    ∃ i v, test n (cutoff n.size) x E i v = true)

theorem found_iff (hb : 2048 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => Or.inl ((table hb).mp hp),?_⟩
  rintro (t | ⟨_,_,_,_,_,pass⟩)
  · exact (table hb).mpr t
  · exact verified hb pass

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (high K n z → Found n → B.yes n z = true)

theorem bridge (large : 2048 ≤ M) (ok : Implements B) : ShortSeeds.Implements B := by
  intro n z hit picked
  have hb := large.trans hit.1
  rw [← ShortSeeds.found_iff hb,found_iff hb]
  exact ok n z hit picked

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  ShortSeeds.frozen B large big (bridge B (by omega) ok) time e3

end BitRace.ShortSeeds.Fiber

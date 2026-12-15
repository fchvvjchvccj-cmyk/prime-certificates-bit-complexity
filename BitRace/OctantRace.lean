import BitRace.Replay.OctantBox
import BitRace.Replay.OctantFixed

/-! 每个素数可用两组条件中的任意一组。选中后失败也可用完整判据预算。 -/
namespace BitRace.Octant.Trial
open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Finset

variable {S : Type} {K M n p : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} (T : Trial e hk f M S)

/-- 包括失败在内，所有费用针对同一有限控制表。 -/
def Ready (p : ℕ) :=
  (T.Risk p 128 ∧ T.Limit p (p.size^2/2)) ∨
  (T.Risk p (2*p.size) ∧ T.Limit p (11*p.size^2/20))

theorem paid (large : 16384 ≤ K) (big : 8*K ≤ M) (hp : p.Prime) (hb : M ≤ p.size)
    (ok : T.Ready p) :
    (((T.job large big).core large big).tree p).Pays p.size := by
  let C := (T.job large big).core large big
  let t := C.tree p
  let A := chosen f p t
  have sub : A ⊆ t.leaves := filter_subset _ _
  have portion := eighth f p (by unfold WordScan.width;omega : 3 ≤ WordScan.width p.size) (C.leaf p)
  rcases ok with ⟨risk,lim⟩ | ⟨risk,lim⟩
  · obtain ⟨yes,no⟩ := T.price_bound large big hp hb lim
    have a := T.loss large big hb risk
    apply fixed_rate large (big.trans hb) sub portion _ yes no
    exact_mod_cast a.le
  · obtain ⟨yes,no⟩ := T.price_bound large big hp hb lim
    have a := T.loss large big hb risk
    apply pays (by omega) sub portion.ge _ yes no (forward large (big.trans hb))
    exact_mod_cast a

theorem generate (large : 16384 ≤ K) (big : 8*K ≤ M)
    (valid : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p) :
    ∀ b ≥ M, GenerateAll ((T.job large big).core large big).tree b := by
  intro b hb p hp hs
  subst b
  exact T.paid large big hp hb (valid p hp hb)

theorem prime_budget (large : 16384 ≤ K) (big : 8*K ≤ M) (hb : M ≤ p.size)
    (valid : T.Ready p) : (T.job large big).Remaining p 0 := by
  apply T.time_prime large big hb
  rcases valid with ⟨_,limit⟩ | ⟨_,limit⟩
  · intro z hit sel
    have := limit z hit sel
    omega
  · exact limit

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : T.Safe) (valid : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : D3.Frozen := by
  let J := T.job large big
  exact J.assemble (a := 0) (c := c) large big (T.safe large big ok)
    (T.generate large big valid)
    (fun p hp hb => (J.exact_deadline large big hb 0).mpr
      (T.prime_budget large big hb (valid p hp hb)))
    (fun n hn hb => (J.exact_deadline large big hb c).mpr
      ((T.deadline large big hb c).mpr (e3 n hn hb)))

theorem box_frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : T.Box) (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : D3.Frozen := by
  apply T.frozen large big (T.box_safe ok) _ e3
  intro p hp hb
  exact Or.inr ⟨T.box_hit hp (by omega) hb ok,limit p hp hb⟩

end BitRace.Octant.Trial

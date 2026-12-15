import BitRace.Replay.PrefixCoverage
import BitRace.Replay.PrefixCost

/-! The actual backend is responsible for making the list, checking
retained primes, realizing all the arithmetic and paying for every leaf. -/
namespace BitRace.ShortOrder.Prefix
open WordScan Replay

/-- A different order of factor requests can be used on each word. -/
def Covers (p : ℕ) (auth : ℕ → Bool) (l : List ℕ) : Prop :=
  ∃ u, Split p u l ∧ u ≤ 2^(p.size/256) ∧ ∀ q ∈ l, auth q = true

/-- The same exceptional set works for every order and every allowed
unfactored cofactor. Nothing is assumed about the list on composites. -/
def Implements {S : Type} (B : Backend S) (auth : ℕ → Bool) (n : ℕ) :=
  ∀ z : Bits, z.length = width n.size → ∃ l,
    (n.Prime → Covers n auth l) ∧ B.yes n z = (test auth n (OrderSample.base z) l).yes

theorem high_hits {S : Type} {B : Backend S} {auth : ℕ → Bool} {p : ℕ} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (h : Implements B auth p) : HighHits B p := by
  intro z len large
  obtain ⟨l,cover,eq⟩ := h z len
  obtain ⟨u,sp,bound,pr⟩ := cover hp
  obtain ⟨pos,lt⟩ := OrderSample.base_small (p := p) (by omega) (z := z)
    (len.trans_le (width_small (by omega)))
  exact eq.trans (complete hp sp pr bound pos lt large)

theorem all_lists {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size) {A : Finset ℕ}
    (small : ∀ x ∈ A, 0 < x ∧ x < 2*2^width p.size)
    (bad : ∀ x ∈ A, ∃ auth l, Covers p auth l ∧ (test auth p x l).yes = false) :
    2*p.size*A.card < 2^width p.size := by
  apply square_count hp hb small
  intro x hx
  obtain ⟨px,lt⟩ := small _ hx
  obtain ⟨auth,l,⟨u,sp,bound,pr⟩,fail⟩ := bad x hx
  have := cross_products (p := p) (by omega)
  by_contra! high
  exact Bool.false_ne_true (fail.symm.trans (complete hp sp pr bound px (by nlinarith) high))

theorem pay_F {S : Type} (B : Backend S) {auth : ℕ → Bool} {a m : ℕ}
    (hm : 131072+2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (spec : ∀ p : ℕ, p.Prime → m ≤ p.size → Implements B auth p) :
    ∀ b ≥ m, GenerateAll B.tree b := by
  apply B.rate_to_F (a := a) (by omega) e2
  exact fun p hp hs => .inr (square_rate B hp (by omega)
    (high_hits hp (by omega) (spec p hp hs)))

theorem frozen {S : Type} [Fintype S] (B : Backend S) {auth : ℕ → Bool} {a c m : ℕ}
    (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (spec : ∀ n : ℕ, m ≤ n.size → Implements B auth n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen (a := a) (c := c) (m := m) (by omega) ?_
    (fun p hp hs => (small p hs).1 hp) e2 e3 ?_
  · intro n z len accept
    rcases lt_or_ge n.size m with tiny | large
    · exact (small n tiny).2 z len accept
    · obtain ⟨_,_,eq⟩ := spec n large z len
      exact sound safe (eq.symm.trans accept)
  · intro p hp hs
    exact .inr (square_rate B hp (by omega) (high_hits hp (by omega) (spec p hs)))

end BitRace.ShortOrder.Prefix

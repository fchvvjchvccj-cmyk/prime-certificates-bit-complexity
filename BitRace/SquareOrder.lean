import BitRace.ShortOrder
import BitRace.Replay.HighOrder
import BitRace.Replay.ProjectedOrder

/-! A single fixed scanner suffices even when the successful basis must
survive partial projection and have squared order above the input. -/
namespace BitRace.ShortOrder

open Finset WordScan Replay

/-- A checkable order statement with a free choice of which part to factor.
The same high-order bases work for all splits at once. -/
def Ready (n a : ℕ) : Prop :=
  ∀ u l, Split n u l → u ≤ 2^(n.size/256) → projected n a u l = true

theorem fullSplit {n : ℕ} (hn : 1 < n) : Split n 1 (n-1).primeFactorsList := by
  have nz : n-1 ≠ 0 := by omega
  refine ⟨?_, fun _ hq => ((Nat.mem_primeFactorsList nz).mp hq).1⟩
  rw [one_mul, Nat.prod_primeFactorsList nz]
  omega

theorem ready_sound {n x : ℕ} (hn : 1 < n) (h : Ready n x) : n.Prime :=
  projected_sound (fullSplit hn).2
    (h _ _ (fullSplit hn) (Nat.one_le_pow _ _ (by decide)))

theorem ready_of_large {p x : ℕ} (hp : p.Prime) (pos : 0 < x) (lt : x < p)
    (high : 2^height p.size < orderOf (x : ZMod p)) : Ready p x :=
  fun _ _ sp bound => projected_complete hp sp bound pos lt high

theorem count_not_ready {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size)
    {A : Finset ℕ} (small : ∀ x ∈ A, 0 < x ∧ x < 2*2^width p.size)
    (bad : ∀ x ∈ A, ¬Ready p x) : 2*p.size*A.card < 2^width p.size := by
  apply square_count hp hb small
  intro x hx
  obtain ⟨px,lt⟩ := small _ hx
  have := cross_products (p := p) (by omega)
  exact le_of_not_gt fun hi => bad x hx (ready_of_large hp px (by nlinarith) hi)

/-- Primality iff one and the same base works for *all* permitted splits. -/
theorem prime_iff_ready {n : ℕ} (hb : 131072 ≤ n.size) :
    n.Prime ↔ ∃ x ∈ Ico (2^width n.size) (2*2^width n.size), Ready n x := by
  constructor
  · intro hp
    by_contra! fail
    let N := 2^width n.size
    have pos : 0 < N := by unfold N; positivity
    have count := count_not_ready hp hb (A := Ico N (2*N))
      (fun x h => ⟨pos.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩) fail
    rw [Nat.card_Ico, show 2*N-N=N by omega] at count
    exact count.not_ge (show N ≤ 2 * n.size * N from Nat.le_mul_of_pos_left _ (by omega))
  · rintro ⟨x,_,ready⟩
    exact ready_sound (by
      by_contra! h
      have : n.size ≤ 1 := Nat.size_le.mpr (by omega)
      omega) ready

/-- A backend may select a different split on each leaf. It can reject
composites early. The timing bounds are independent obligations. -/
def CoversSplit {S : Type} (B : Backend S) (p : ℕ) :=
  ∀ z : Bits, z.length = width p.size → ∃ u l, Split p u l ∧ u ≤ 2^(p.size/256) ∧
    (projected p (OrderSample.base z) u l = true → B.yes p z = true)

theorem highHits_of_covers {S : Type} {B : Backend S} {p : ℕ} (hp : p.Prime)
    (hb : 131072 ≤ p.size) (cover : CoversSplit B p) : HighHits B p := by
  intro z len large
  obtain ⟨u,l,sp,bound,yes⟩ := cover z len
  obtain ⟨pos,lt⟩ := OrderSample.base_small (p := p) (by omega) (z := z)
    (len.trans_le (width_small (by omega)))
  exact yes (ready_of_large hp pos lt large u l sp bound)

theorem square_F {S : Type} (B : Backend S) {a m : ℕ} (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → CoversSplit B p) :
    ∀ b ≥ m, GenerateAll B.tree b := by
  apply B.rate_to_F (a := a) (by omega) e2
  exact fun p hp hs => .inr (square_rate B hp (by omega)
    (highHits_of_covers hp (by omega) (cover p hp hs)))

/-- On accepting leaves, the success of a sound check suffices. No
factorization is demanded for leaves that reject. -/
def SafeSplit {S : Type} (B : Backend S) (n : ℕ) :=
  ∀ z : Bits, z.length = width n.size → B.yes n z = true →
    ∃ x u l, (∀ q ∈ l, Nat.Prime q) ∧ projected n x u l = true

theorem square_frozen {S : Type} [Fintype S] (B : Backend S) {a c m : ℕ}
    (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ n : ℕ, m ≤ n.size → SafeSplit B n)
    (cover : ∀ p : ℕ, p.Prime → m ≤ p.size → CoversSplit B p)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen (a := a) (c := c) (m := m) (by omega) ?_
    (fun p hp hs => (small p hs).1 hp) e2 e3 ?_
  · intro n z len accept
    rcases lt_or_ge n.size m with tiny | large
    · exact (small n tiny).2 z len accept
    · obtain ⟨_,_,_,pr,good⟩ := safe n large z len accept
      exact projected_sound pr good
  · intro p hp hs
    exact .inr (square_rate B hp (by omega)
      (highHits_of_covers hp (by omega) (cover p hp hs)))

end BitRace.ShortOrder

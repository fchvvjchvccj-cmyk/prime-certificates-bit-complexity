import BitRace.SharedRace

/-! The global order argument only needs enough independent atoms.
They may be composite and may be chosen after inspecting the input. -/
namespace BitRace.ShortSeeds.Atoms

open Finset EF.Criterion.Smooth
variable {n k H a b : ℕ} {S A B : Finset ℕ} {z w : Ratio}

def Suitable (S : Finset ℕ) (H : ℕ) :=
  (∀ a ∈ S, 1 < a ∧ a ≤ H) ∧ ∀ a ∈ S, a.Coprime (amount (S.erase a))

/-- Disjoint equal-size choices in either direction. -/
def pairs (S : Finset ℕ) (k : ℕ) : Finset Ratio :=
  (S.powersetCard k).sigma fun A => (S \ A).powersetCard k

theorem count (S : Finset ℕ) (k : ℕ) :
    (pairs S k).card = (S.card.choose k)*((S.card-k).choose k) := by
  rw [pairs,card_sigma]
  apply Eq.trans (sum_congr (s₂ := S.powersetCard k)
    (g := fun _ => (S.card-k).choose k) rfl ?_)
  · rw [sum_const,smul_eq_mul,card_powersetCard]
  intro t h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
  rw [card_powersetCard,card_sdiff_of_subset sub,eq]

theorem primes (sub : S ⊆ pool H) : Suitable S H := by
  refine ⟨fun a h => ⟨(mem_pool.mp (sub h)).1.one_lt,(mem_pool.mp (sub h)).2⟩,?_⟩
  intro a ha
  apply Nat.coprime_prod_right_iff.mpr
  intro b hb
  obtain ⟨ne,mem⟩ := mem_erase.mp hb
  exact (Nat.coprime_primes (mem_pool.mp (sub ha)).1 (mem_pool.mp (sub mem)).1).mpr ne.symm

theorem excludes (h : Suitable S H) (sub : A ⊆ S) (ha : a ∈ S) (ne : a ∉ A) :
    a.Coprime (amount A) := by
  have part : A ⊆ S.erase a := fun b hb => mem_erase.mpr
    ⟨fun eq => ne (eq ▸ hb),sub hb⟩
  exact (h.2 a ha).of_dvd_right (prod_dvd_prod_of_subset _ _ _ part)

theorem subset_of_equal (h : Suitable S H) (ha : A ⊆ S) (hb : B ⊆ S)
    (eq : amount A = amount B) : A ⊆ B := by
  intro a mem
  by_contra missing
  have dvd : a ∣ amount B := eq ▸ (dvd_prod_of_mem (fun i => i) mem : a ∣ amount A)
  have u := (excludes h hb (ha mem) missing).of_dvd_right dvd
  exact (h.1 a (ha mem)).1.ne' (by simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] using u)

theorem recover (h : Suitable S H) (ha : A ⊆ S) (hb : B ⊆ S)
    (eq : amount A = amount B) : A = B :=
  Subset.antisymm (subset_of_equal h ha hb eq) (subset_of_equal h hb ha eq.symm)

theorem info (h : Suitable S H) (hz : z ∈ pairs S k) :
    z.1 ⊆ S ∧ z.2 ⊆ S ∧ z.1.card = k ∧ z.2.card = k ∧
    (amount z.1).Coprime (amount z.2) := by
  obtain ⟨ma,mb⟩ := mem_sigma.mp hz
  obtain ⟨aa,ca⟩ := mem_powersetCard.mp ma
  obtain ⟨bb,cb⟩ := mem_powersetCard.mp mb
  have sub := bb.trans sdiff_subset
  refine ⟨aa,sub,ca,cb,Nat.coprime_prod_left_iff.mpr ?_⟩
  intro a mem
  exact excludes h sub (aa mem) (fun eq => (mem_sdiff.mp (bb eq)).2 mem)

theorem scale (h : Suitable S H) (ha : A ⊆ S) (ca : A.card = k) :
    0 < amount A ∧ amount A ≤ H^k := by
  refine ⟨prod_pos fun i hi => lt_trans (by decide : 0 < 1) (h.1 i (ha hi)).1,?_⟩
  rw [← ca,← prod_const]
  exact prod_le_prod fun i hi => (h.1 i (ha hi)).2

theorem unique (h : Suitable S H) (hz : z ∈ pairs S k) (hw : w ∈ pairs S k)
    (eq : amount z.1*amount w.2 = amount w.1*amount z.2) : z = w := by
  obtain ⟨a,b,c,_,cop⟩ := info h hz
  obtain ⟨a',b',_,_,cop'⟩ := info h hw
  have left : amount z.1 = amount w.1 := Nat.dvd_antisymm
    (cop.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right _ _))
    (cop'.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right _ _))
  have right : amount w.2 = amount z.2 := Nat.mul_left_cancel (scale h a c).1
    (by rwa [← left] at eq)
  exact Sigma.ext (recover h a a' left) (heq_of_eq (recover h b b' right.symm))

end BitRace.ShortSeeds.Atoms

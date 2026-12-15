import BitRace.Replay.LocalLinks

/-! Derive a power projection by integer combinations of verified
rows. The arbitrary relation graph need not be an addition chain.
Only the consequence in the proof uses a large group power. -/
namespace BitRace.Relations
open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {n q r t F : ℕ} {x : I → ℕ} {E : J → Link I} {i j : I}

/-- These are ordinary integer equations in the supplied coefficients.
An implementation has to construct or check the certificates. -/
def Projects (E : J → Link I) (i j : I) (t : ℕ) : Prop :=
  ∃ v : J → ℤ, ∀ k, ∑ s, v s * matrix E s k = (t:ℤ)*basis i k - basis j k

theorem project {G : Type} [CommGroup G] {y : I → G}
    (rows : ∀ s, eval y (matrix E s) = 1) (cert : Projects E i j t) :
    y i ^ t = y j := by
  obtain ⟨v,eq⟩ := cert
  have hit : eval y ((t:ℤ) • basis i + (-1 : ℤ) • basis j) = 1 := by
    apply linear rows v
    intro k
    rw [eq,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [add,scale,scale,from_basis,from_basis,zpow_natCast,zpow_neg_one,mul_inv_eq_one] at hit
  exact hit

def OrderData (n F : ℕ) (x : I → ℕ) (E : J → Link I) (i : I) : Prop :=
  0 < F ∧ Valid n x E ∧ (∃ o, x o = 1 ∧ Projects E i o F) ∧
    ∀ r ∈ F.primeFactors, ∃ j, live n (x j) ∧ Projects E i j (F/r)

theorem order_exact (proof : OrderData n F x E i) (prime : q.Prime) (dv : q ∣ n) :
    orderOf (lift proof.2.1 dv i) = F := by
  have rows := reduce proof.2.1 dv
  apply orderOf_eq_of_pow_and_pow_div_prime
  · obtain ⟨o,one,cert⟩ := proof.2.2.1
    rw [project rows cert]
    apply Units.ext
    simp only [lift,ZMod.coe_unitOfCoprime,one,Nat.cast_one,Units.val_one]
  · intro r pr hr
    obtain ⟨j,hj,cert⟩ := proof.2.2.2 r (Nat.mem_primeFactors.mpr ⟨pr,hr,proof.1.ne'⟩)
    rw [project rows cert]
    exact nontrivial proof.2.1 prime dv hj

theorem congruence (proof : OrderData n F x E i) (prime : q.Prime) (dv : q ∣ n) :
    F ∣ q-1 := by
  let : Fact q.Prime := ⟨prime⟩
  rw [← order_exact proof prime dv,← ZMod.card_units q]
  exact orderOf_dvd_card

theorem square (hn : 1 < n) (size : n < (F+1)^2) (proof : OrderData n F x E i) :
    n.Prime := by
  by_contra bad
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have lo := p.one_lt
  have h := Nat.le_of_dvd (show 0 < n.minFac-1 by omega) (congruence proof p (Nat.minFac_dvd n))
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  exact size.not_ge ((Nat.pow_le_pow_left (show F+1 ≤ n.minFac by omega) 2).trans sq)

open EF.Criterion EF.Criterion.Window BitRace.Replay.Composite in
theorem cube {u : ℕ} (hn : 1 < n) (shape : n = F*u+1) (size : n < F^3)
    (proof : OrderData n F x E i) (clear : ¬ Hit F u 0) : n.Prime := by
  by_contra bad
  have forced : Forced n F := fun _ prime dv _ => congruence proof prime dv
  exact clear ((cubic proof.1 shape size).mp (visible_of_forced hn bad forced))

end BitRace.Relations

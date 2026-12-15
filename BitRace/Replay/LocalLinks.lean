import BitRace.Replay.RelationRows

/-! A local relation is one product congruence, even when its
consequence involves a large determinant. -/
namespace BitRace.Relations
open Finset

structure Link (I : Type) where
  a : I
  b : I
  c : I

variable {I J : Type} [Fintype I] [DecidableEq I] {n q : ℕ}

def basis (i : I) (k : I) : ℤ := if i = k then 1 else 0

def matrix (E : J → Link I) : Matrix J I ℤ :=
  Matrix.of fun j => basis (E j).a + basis (E j).b + (-1 : ℤ) • basis (E j).c

def Valid (n : ℕ) (x : I → ℕ) (E : J → Link I) :=
  (∀ i, (x i).Coprime n) ∧
  ∀ j, x (E j).a * x (E j).b ≡ x (E j).c [MOD n]

def live (n a : ℕ) := 0 < a ∧ n.Coprime (a-1)

variable {x : I → ℕ} {E : J → Link I}

theorem from_basis {G : Type} [CommGroup G] (y : I → G) (i : I) :
    eval y (basis i) = y i := (single y i 1).trans (zpow_one _)

theorem from_link {G : Type} [CommGroup G] {y : I → G} {j : J}
    (eq : y (E j).a * y (E j).b = y (E j).c) : eval y (matrix E j) = 1 := by
  change eval y (basis (E j).a + basis (E j).b + (-1 : ℤ) • basis (E j).c) = 1
  rw [add,add,scale,from_basis,from_basis,from_basis,eq,zpow_neg_one,mul_inv_cancel]

omit [Fintype I] [DecidableEq I] in
def lift (valid : Valid n x E) (dv : q ∣ n) (i : I) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (x i) ((valid.1 i).of_dvd_right dv)

theorem reduce (valid : Valid n x E) (dv : q ∣ n) (j : J) :
    eval (lift valid dv) (matrix E j) = 1 := by
  apply from_link
  apply Units.ext
  simp only [lift,Units.val_mul,ZMod.coe_unitOfCoprime,← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((valid.2 j).of_dvd dv)

omit [Fintype I] [DecidableEq I] in
theorem nontrivial (valid : Valid n x E) (prime : q.Prime) (dv : q ∣ n) {i : I}
    (h : live n (x i)) : lift valid dv i ≠ 1 := by
  intro eq
  have one : (x i : ZMod q) = 1 := by
    simpa only [lift,ZMod.coe_unitOfCoprime,Units.val_one] using congrArg Units.val eq
  apply prime.coprime_iff_not_dvd.mp (h.2.of_dvd_left dv)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h.1,Nat.cast_one,one,sub_self]

theorem factor {E : I → Link I} (valid : Valid n x E) (prime : q.Prime) (dv : q ∣ n)
    {i : I} (h : live n (x i)) (det : (matrix E).det.natAbs.Prime) :
    (matrix E).det.natAbs ∣ q-1 := by
  let : Fact q.Prime := ⟨prime⟩
  have ord := forced (reduce valid dv) (nontrivial valid prime dv h) det
  rw [← ord,← ZMod.card_units q]
  exact orderOf_dvd_card

theorem prime_of_links {E : I → Link I} (hn : 1 < n) (valid : Valid n x E)
    {i : I} (h : live n (x i)) (det : (matrix E).det.natAbs.Prime)
    (size : n < ((matrix E).det.natAbs+1)^2) : n.Prime := by
  by_contra bad
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := factor valid p (Nat.minFac_dvd n) h det
  have lo := Nat.le_of_dvd (by have := p.one_lt;omega : 0 < n.minFac-1) dv
  have nm := p.one_lt
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  exact size.not_ge ((Nat.pow_le_pow_left (by omega : (matrix E).det.natAbs+1 ≤ n.minFac) 2).trans sq)

end BitRace.Relations

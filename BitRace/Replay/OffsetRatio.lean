import BitRace.GramRace

/-! Normalize a four-index relation by a reference vertex in the
proof, without computing the inverse in the actual check. -/
namespace BitRace.Offset.Ratio
open BitRace.Relations

structure Row (I : Type) where
  a : Option I
  b : Option I
  c : Option I
  e : Option I

variable {I : Type} [DecidableEq I] [Fintype I]
    {n q r s : ℕ} {x : Option I → ℕ} {E : I → Row I}

def col : Option I → I → ℤ
  | none => 0
  | some i => basis i

def mat (E : I → Row I) : Matrix I I ℤ :=
  Matrix.of fun j => col (E j).a + col (E j).b +
    (-1:ℤ) • (col (E j).c + col (E j).e)

def Valid (n : ℕ) (x : Option I → ℕ) (E : I → Row I) :=
  (∀ i, (x i).Coprime n) ∧ ∀ j,
    x (E j).a*x (E j).b ≡ x (E j).c*x (E j).e [MOD n]

omit [Fintype I] [DecidableEq I] in
def unitAt (h : Valid n x E) (dv : q ∣ n) (i : Option I) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (x i) ((h.1 i).of_dvd_right dv)

omit [Fintype I] [DecidableEq I] in
def relative (h : Valid n x E) (dv : q ∣ n) (i : I) : (ZMod q)ˣ :=
  unitAt h dv (some i) / unitAt h dv none

theorem portion (h : Valid n x E) (dv : q ∣ n) (i : Option I) :
    eval (relative h dv) (col i) = unitAt h dv i / unitAt h dv none := by
  cases i with
  | none => simp [eval,col]
  | some i => exact from_basis _ _

theorem reduce (h : Valid n x E) (dv : q ∣ n) (j : I) :
    eval (relative h dv) (mat E j) = 1 := by
  let u := unitAt h dv
  have eq : u (E j).a*u (E j).b = u (E j).c*u (E j).e := by
    apply Units.ext
    simp only [u,unitAt,Units.val_mul,ZMod.coe_unitOfCoprime,← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((h.2 j).of_dvd dv)
  change eval (relative h dv) (col (E j).a + col (E j).b +
    (-1:ℤ) • (col (E j).c + col (E j).e)) = 1
  simp only [BitRace.Relations.add,BitRace.Relations.scale,portion,zpow_neg_one,mul_inv_eq_one]
  rw [div_mul_div_comm,div_mul_div_comm]
  exact congrArg (fun v => v / (u none * u none)) eq

omit [Fintype I] [DecidableEq I] in
theorem distinguish (h : Valid n x E) (pr : q.Prime) (dv : q ∣ n) {i : I}
    (le : x none ≤ x (some i)) (diff : n.Coprime (x (some i)^s-x none^s)) :
    ¬ orderOf (relative h dv i) ∣ s := by
  intro d
  have eq := orderOf_dvd_iff_pow_eq_one.mp d
  rw [relative,div_pow,div_eq_one] at eq
  have same := congrArg Units.val eq
  simp only [Units.val_pow_eq_pow_val,unitAt,ZMod.coe_unitOfCoprime] at same
  apply pr.coprime_iff_not_dvd.mp (diff.of_dvd_left dv)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.pow_le_pow_left le _),
    Nat.cast_pow,Nat.cast_pow,same,sub_self]

theorem factor (h : Valid n x E) (prime : q.Prime) (dv : q ∣ n) {i : I}
    (le : x none ≤ x (some i)) (diff : n.Coprime (x (some i)^s-x none^s))
    (pr : r.Prime) (cert : (mat E).det.natAbs ∣ s*r) : r ∣ q-1 := by
  let : Fact q.Prime := ⟨prime⟩
  let z := relative h dv i
  have mul : orderOf z ∣ s*r := (order_divides (reduce h dv) i).trans cert
  have div : r ∣ orderOf z := by
    by_contra no
    have cop := (pr.coprime_iff_not_dvd.mpr no).symm
    exact distinguish h prime dv le diff (cop.dvd_of_dvd_mul_right mul)
  rw [← ZMod.card_units q]
  exact div.trans orderOf_dvd_card

theorem prime_of_ratio (hn : 1 < n) (h : Valid n x E) {i : I}
    (le : x none ≤ x (some i)) (diff : n.Coprime (x (some i)^s-x none^s))
    (pr : r.Prime) (cert : (mat E).det.natAbs ∣ s*r)
    (size : n < (r+1)^2) : n.Prime := by
  by_contra bad
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have lo := p.one_lt
  have dv := factor h p (Nat.minFac_dvd n) le diff pr cert
  have low := Nat.le_of_dvd (show 0 < n.minFac-1 by omega) dv
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  exact size.not_ge ((Nat.pow_le_pow_left (show r+1 ≤ n.minFac by omega) 2).trans sq)

theorem doubled (hn : 1 < n) (h : Valid n x E) {i : I}
    (le : x none ≤ x (some i))
    (diff : n.Coprime ((x (some i)-x none)*(x (some i)+x none)))
    (pr : r.Prime) (cert : (mat E).det.natAbs ∣ 2*r)
    (size : n < (r+1)^2) : n.Prime := by
  have eq : x (some i)^2-x none^2 = (x (some i)-x none)*(x (some i)+x none) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,mul_comm (x none) (x (some i)),sq,sq]
    omega
  exact prime_of_ratio hn h le (eq.symm ▸ diff) pr cert size

end BitRace.Offset.Ratio

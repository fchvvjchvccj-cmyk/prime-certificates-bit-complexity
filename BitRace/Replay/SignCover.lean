import BitRace.Replay.SignStock
import BitRace.CharacterRace

/-! Exponentiation is only used in the counting proof. Checking
the sign constraints needs a diagonal table of Jacobi symbols. -/
namespace BitRace.PowerClass.Sign
open Finset
variable {n h r : ℕ}

structure Rows (r : ℕ) where
  d : Fin r → ℤ
  u : Fin r → ℕ

namespace Rows

variable {A : Rows r}

structure Valid (n h : ℕ) (A : Rows r) : Prop where
  large : 1 < h
  unit : n.Coprime h
  size : h.totient = 2^r * period n h
  support : ∀ i, Supports h (A.d i)
  input : ∀ i, jacobiSym (A.d i) n = 1
  odd : ∀ i, Odd (A.u i)
  other : ∀ i, (A.u i).Coprime h
  signs : ∀ i j, jacobiSym (A.d i) (A.u j) = if i=j then -1 else 1

def word (A : Rows r) (S : Finset (Fin r)) := ∏ i ∈ S, A.u i

theorem Valid.odds (v : Valid n h A) (S : Finset (Fin r)) : Odd (A.word S) := by
  unfold word
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact odd_one
  | @insert i s fresh ih => rw [prod_insert fresh];exact (v.odd i).mul ih

theorem Valid.units (v : Valid n h A) (S : Finset (Fin r)) :
    (A.word S).Coprime h :=
  Nat.coprime_prod_left_iff.mpr (fun _ _ => v.other _)

theorem Valid.observed (v : Valid n h A) (S : Finset (Fin r)) (i : Fin r) :
    jacobiSym (A.d i) (A.word S) = if i ∈ S then -1 else 1 := by
  induction S using Finset.induction_on with
  | empty => simp [word]
  | @insert j s fresh ih =>
    have e : A.word (insert j s) = A.u j*A.word s := prod_insert fresh
    have nz {u : ℕ} (hu : Odd u) : u ≠ 0 := by obtain ⟨_,eq⟩ := hu;omega
    rw [e,jacobiSym.mul_right' _ (nz (v.odd j)) (nz (v.odds s)),v.signs,ih]
    by_cases eq : i=j
    · subst i
      simp [fresh]
    simp [eq]

abbrev Token (n h r : ℕ) := Finset (Fin r) × Fin (period n h)

def data (n : ℕ) (A : Rows r) (S : Finset (Fin r)) (i : ℕ) := A.word S * n^i

theorem Valid.read (v : Valid n h A) (odd : Odd n) (S : Finset (Fin r)) (i j) :
    jacobiSym (A.d j) (data n A S i) = if j ∈ S then -1 else 1 := by
  have nz {u : ℕ} (hu : Odd u) : u ≠ 0 := by obtain ⟨_,eq⟩ := hu;omega
  rw [data,jacobiSym.mul_right' _ (nz (v.odds S)) (nz (odd.pow : Odd (n^i))),
    jacobiSym.pow_right,v.input,one_pow,mul_one,v.observed]

def code (v : Valid n h A) (x : Token n h r) : (ZMod h)ˣ :=
  ZMod.unitOfCoprime (data n A x.1 x.2.val) ((v.units x.1).mul_left (v.unit.pow_left _))

theorem Valid.separate (v : Valid n h A) (odd : Odd n) :
    Function.Injective (code v) := by
  rintro ⟨S,i⟩ ⟨T,j⟩ same
  have eq := congrArg (fun z : (ZMod h)ˣ => (z:ZMod h)) same
  change (data n A S i.val:ZMod h) = (data n A T j.val:ZMod h) at eq
  have cmp := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have flags : S=T := by
    ext k
    have signs := (v.support k).agree ((v.odds S).mul odd.pow) ((v.odds T).mul odd.pow) cmp
    change jacobiSym (A.d k) (data n A S i.val) = jacobiSym (A.d k) (data n A T j.val) at signs
    rw [v.read odd,v.read odd] at signs
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp [s,t] at signs ⊢
  subst T
  have periods := Nat.ModEq.cancel_left_of_coprime (v.units S).symm.gcd_eq_one cmp
  have ex := (periodic (by have := v.large;omega) v.unit).mp periods
  exact Prod.ext rfl (Fin.ext (ex.eq_of_lt_of_lt i.isLt j.isLt))

end Rows
end BitRace.PowerClass.Sign


/-! Because the powers and the independent sign patterns exhaust
the units, only the powers remain possible for a prime divisor. -/
namespace BitRace.PowerClass.Sign
open Finset
variable {n h k r m : ℕ} {A : Rows r} {S : Stock m}

namespace Rows

theorem Valid.full (v : Valid n h A) (odd : Odd n) :
    Function.Surjective (code v) := by
  let : NeZero h := ⟨by have := v.large;omega⟩
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
  exact ⟨v.separate odd,by
    rw [ZMod.card_units_eq_totient,v.size]
    simp only [Token,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]⟩

theorem Valid.restrict (v : Valid n h A) (odd : Odd n)
    (cert : ∀ i, LocalSquare n (A.d i)) : Restricts n h := by
  refine ⟨v.large,v.unit,?_⟩
  intro p hp dv
  obtain ⟨⟨T,i⟩,eq⟩ := v.full odd (ZMod.unitOfCoprime p (v.unit.of_dvd_left dv))
  have same := congrArg (fun z : (ZMod h)ˣ => (z:ZMod h)) eq.symm
  change (p:ZMod h) = (data n A T i.val:ZMod h) at same
  have cmp := (ZMod.natCast_eq_natCast_iff _ _ _).mp same
  have empty : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have a := (v.support j).agree (odd.of_dvd_nat dv)
      ((v.odds T).mul (odd.pow : Odd (n^i.val))) cmp
    change jacobiSym (A.d j) p = jacobiSym (A.d j) (data n A T i.val) at a
    rw [v.read odd,ite_eq_left hj] at a
    exact (cert j).not_neg hp dv a
  rw [empty,data,word,prod_empty,one_mul] at cmp
  exact ⟨i.val,i.isLt,cmp⟩

theorem Valid.stock (v : Valid n h A) (odd : Odd n) (paid : Paid n S) (plans : Fin r → Recipe m)
    (ok : ∀ i, Claims n S (plans i) (A.d i)) : Restricts n h :=
  v.restrict odd fun i => (ok i).gives paid

theorem Valid.available (v : Valid n h A) (hp : n.Prime) :
    ∃ w : Fin r → Pair, ∀ i, Verified n (A.d i) (w i) := by
  choose w ok using fun i => receipt hp (v.input i)
  exact ⟨w,ok⟩

end Rows
end BitRace.PowerClass.Sign

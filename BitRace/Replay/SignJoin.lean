import BitRace.Replay.SignCover

/-! A whole certificate tree can reference one finite table
of verified integer equations. -/
namespace BitRace.PowerClass.Sign
open Finset
variable {n h k m p i j : ℕ} {S : Stock m}

structure Request (m : ℕ) where
  first : ℤ
  second : ℤ
  recipe : Recipe m

def Request.Valid (n h k : ℕ) (S : Stock m) (r : Request m) :=
  Match n h k r.first r.second ∧ Claims n S r.recipe (r.first*r.second)

def Request.cover (h k n : ℕ) (S : Stock m) (item : Option (Request m)) :=
  Nat.gcd (period n h) (period n k) ∣
    Nat.lcm (period n (Nat.gcd h k)) (if item.isSome then 2 else 1) ∧
  ∀ r, item = some r → Request.Valid n h k S r

theorem Request.agree {r : Request m} (paid : Paid n S) (ok : Valid n h k S r)
    (odd : Odd n) (hp : p.Prime) (dv : p ∣ n)
    (l : p ≡ n^i [MOD h]) (u : p ≡ n^j [MOD k]) : i ≡ j [MOD 2] := by
  obtain ⟨d,y⟩ := ok
  have e := (y.gives paid).not_neg hp dv
  rw [jacobiSym.mul_left,power_sign odd hp dv d.left d.first l,
    power_sign odd hp dv d.right d.second u,← pow_add] at e
  have no : ¬Odd (i+j) := fun o => e o.neg_one_pow
  rw [Nat.odd_iff] at no
  unfold Nat.ModEq
  omega

theorem Request.join {item : Option (Request m)} (odd : Odd n) (paid : Paid n S)
    (left : Restricts n h) (right : Restricts n k)
    (ok : cover h k n S item) : Restricts n (Nat.lcm h k) := by
  have ph := left.1
  have pk := right.1
  have a := left.2.1
  have b := right.2.1
  have high := Nat.lcm_pos (by omega : 0 < h) (by omega : 0 < k)
  refine ⟨ph.trans_le (Nat.le_of_dvd high (Nat.dvd_lcm_left _ _)),(a.mul_right b).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
  intro p hp dv
  obtain ⟨i,_,l⟩ := left.2.2 _ hp dv
  obtain ⟨j,_,r⟩ := right.2.2 _ hp dv
  apply assemble (by omega) (by omega) a b l r
  apply Nat.ModEq.of_dvd ok.1
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have cp := a.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k (by omega)) cp).mp
      ((l.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (r.of_dvd (Nat.gcd_dvd_right _ _)))
  · cases item with
    | none => exact Nat.modEq_one
    | some x => exact Request.agree paid (ok.2 x rfl) odd hp dv l r

inductive Network (m : ℕ) where
  | old (g : Graph)
  | basis (h r : ℕ) (A : Rows r) (plans : Fin r → Recipe m)
  | glue (l r : Network m) (edge : Option (Request m))

namespace Network

def base : Network m → ℕ
  | old g => g.base
  | basis h _ _ _ => h
  | glue l r _ => Nat.lcm l.base r.base

def Valid (n t : ℕ) (S : Stock m) : Network m → Prop
  | old g => g.Valid n t
  | basis h _ A plans => A.Valid n h ∧ ∀ i, Claims n S (plans i) (A.d i)
  | glue l r e => Valid n t S l ∧ Valid n t S r ∧ Request.cover l.base r.base n S e

theorem sound {t : ℕ} {g : Network m} (odd : Odd n) (paid : Paid n S)
    (ok : g.Valid n t S) : Restricts n g.base := by
  induction g with
  | old g => exact Graph.restrict odd ok
  | basis h r A plans => exact ok.1.stock odd paid plans ok.2
  | glue _ _ _ ih jh => exact Request.join odd paid (ih ok.1) (jh ok.2.1) ok.2.2

end Network
end BitRace.PowerClass.Sign

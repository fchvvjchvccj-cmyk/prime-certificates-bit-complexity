import BitRace.Replay.ProjLift

/-! Compare slots to each other. Translating the two input
vectors by different constants changes all cyclic coefficients
by the same quantity. No zero-sum condition is needed here. -/
namespace BitRace.PowerClass.Degree.Projective
open Polynomial Finset Shift.Packed
variable {n h A B : ℕ} [NeZero h]

def Represents (P : (ZMod n)[X]) (B : ℕ) (x : ZMod h → ℕ) :=
  (∀ i, x i ≤ 2*B) ∧ pol (centred n B x)=P

theorem Short.encode {P : (ZMod n)[X]} {b : ℕ} (small : Short b P)
    (lo : P.natDegree < h) : ∃ x : ZMod h → ℕ, Represents P (2^b) x := by
  choose w sz eq using small
  let x (i : ZMod h) := (w i.val+↑(2^b:ℕ)).toNat
  have exact' (i : ZMod h) : (x i:ℤ)=w i.val+↑(2^b:ℕ) := by
    have bound := sz i.val
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨x,fun i => by have := exact' i;have := sz i.val;omega,?_⟩
  have name : centred n (2^b) x = (fun i => P.coeff i.val) := by
    funext i
    have e := congrArg (Int.cast : ℤ → ZMod n) (exact' i)
    rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast,eq] at e
    exact sub_eq_iff_eq_add.mpr e
  rw [name,readback P lo]

theorem offset (n A B : ℕ) (x y : ZMod h → ℕ) (j : ZMod h) :
    cyc (centred n A x) (centred n B y) j =
      ((cyc x y j:ℕ):ZMod n) +
        ((h:ZMod n)*A*B-(A:ZMod n)*(∑ i, (y i:ZMod n))-(B:ZMod n)*(∑ i, (x i:ZMod n))) := by
  have slide : ∑ i, (y (j-i):ZMod n) = ∑ i, (y i:ZMod n) :=
    Equiv.sum_comp (Equiv.subLeft j) (fun i => (y i:ZMod n))
  unfold cyc centred
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,Nat.cast_sum,Nat.cast_mul]
  rw [slide]
  ring

theorem flat (n A B : ℕ) (x y : ZMod h → ℕ) (j : ZMod h) :
    (∀ i, cyc (centred n A x) (centred n B y) i = cyc (centred n A x) (centred n B y) j)
    ↔ ∀ i, cyc x y i ≡ cyc x y j [MOD n] := by
  apply forall_congr'
  intro i
  rw [offset,offset,add_left_inj,ZMod.natCast_eq_natCast_iff]

theorem constant (n : ℕ) [Fact h.Prime] (z : ZMod n) :
    pol (fun _ : ZMod h => z)=C z*cyclotomic h (ZMod n) := by
  rw [← Degree.ones]
  simp only [pol,mul_sum,C_1,one_mul]

end BitRace.PowerClass.Degree.Projective

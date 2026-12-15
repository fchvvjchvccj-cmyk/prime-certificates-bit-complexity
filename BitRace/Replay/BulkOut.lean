import BitRace.Replay.BulkFirst

/-! The simultaneous low blocks and the carries to the next
physical column. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Shift.Packed
variable {K h : ℕ} [NeZero h]

theorem mark (b : Bool) (m : ℕ) :
    decide ((b.toNat+2*m)%2=1)=b ∧ (b.toNat+2*m)/2=m := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Bool.toNat_lt _),
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (Bool.toNat_lt _),zero_add]
  simp

theorem mark_in (m : ℕ) : (decide (m%2=1)).toNat+2*(m/2)=m := by
  have := Nat.mod_add_div m 2
  have := Nat.mod_lt m (by decide : 0<2)
  by_cases hm : m%2=1 <;> simp [hm] <;> omega

theorem arithmetic (q : Control h K) (x y t a : Vector h) (n m r : ℕ)
    (hr : held q x y m a) (j : ZMod h) :
    let v := tick q (cell K x y t n m r)
    let T := sumAt q a y t
    (v.2.1 j).2.2.1 = MulDigit.digit K (T j) ∧
    sumAt v.1 a (divide K y) (divide K t) j = T j / 2^K := by
  let w := if m%2=1 then digitAt K x else q.1
  let B := 2^K
  let k := columnSum w (digitAt K y) q.2.1 (digitAt K t) j
  have eq : sumAt q a y t j = k+B*(t j/B+cyc a (divide K y) j) := by
    have e := (read q x y t a n m r hr).2 j
    change cyc (numbers w) (numbers (digitAt K y)) j = _ at e
    unfold k columnSum sumAt
    rw [e,split_sum a y K]
    change _ = (q.2.1 j).val + t j%2^K + _ + 2^K*(t j/2^K+_)
    linarith only [Nat.mod_add_div (t j) (2^K)]
  have e : (tick q (cell K x y t n m r)).2.1 j =
      (digit K (x j),q.2.2.1 j,digit K k,false) := by
    simp only [tick,cell,decide_eq_true_eq]
    rfl
  have out : ((tick q (cell K x y t n m r)).1.2.1 j).val = k/B := by
    simp only [tick,cell,decide_eq_true_eq]
    rfl
  dsimp only
  rw [e,eq]
  constructor
  · exact Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm
  · rw [Nat.add_mul_div_left _ _ (by unfold B;positivity),sumAt,out]
    exact (Nat.add_assoc _ _ _)

end BitRace.PowerClass.Parallel

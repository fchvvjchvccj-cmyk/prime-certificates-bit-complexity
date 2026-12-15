import BitRace.HalfRace

/-! Exact cyclic convolution on arbitrary rings, including
composite coefficient rings. Multiplication of packed integers
is folded modulo B^h-1, with no complex gate assumptions. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset
variable {h B L : ℕ} [NeZero h]

def cyc {R : Type} [Semiring R] (f g : ZMod h → R) (x : ZMod h) :=
  ∑ i, f i * g (x-i)

theorem reindex {R : Type} [Semiring R] (e : ZMod h ≃+ ZMod h)
    (f g : ZMod h → R) (x : ZMod h) :
    cyc (f ∘ e) (g ∘ e) x = cyc f g (e x) := by
  exact Fintype.sum_equiv e.toEquiv _ _ fun t => by simp

def pack (B : ℕ) (x : ZMod h → ℕ) := ∑ i, x i * B^i.val

omit [NeZero h] in
theorem wrap (pos : 0 < B) : (B:ZMod (B^h-1))^h = 1 := by
  have e : B^h = B^h-1+1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos pos h) : 1 ≤ B^h)).symm
  rw [← Nat.cast_pow]
  conv_lhs => arg 1; rw [e]
  rw [Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

theorem add (pos : 0 < B) (x y : ZMod h) :
    (B:ZMod (B^h-1))^(x+y).val = (B:ZMod (B^h-1))^x.val * (B:ZMod (B^h-1))^y.val := by
  rw [← pow_add,ZMod.val_add]
  calc
    _ = (B:ZMod (B^h-1))^((x.val+y.val)%h+h*((x.val+y.val)/h)) := by
      rw [pow_add,pow_mul,wrap pos,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem multiply (pos : 0 < B) (x y : ZMod h → ℕ) :
    pack B x * pack B y ≡ pack B (cyc x y) [MOD B^h-1] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [pack,cyc,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,sum_mul,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.addLeft i)
  intro j
  rw [show Equiv.addLeft i j=i+j from rfl,add_sub_cancel_left,add pos]
  ring

theorem bound (x y : ZMod h → ℕ) (a : ∀ i, x i ≤ L) (b : ∀ i, y i ≤ L) (j : ZMod h) :
    cyc x y j ≤ h*L^2 := by
  refine (sum_le_sum (s:=univ) (f:=fun i => x i*y (j-i)) (g:=fun _ => L*L)
    (fun i _ => Nat.mul_le_mul (a i) (b (j-i)))).trans ?_
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,pow_two]

end BitRace.PowerClass.Shift.Packed

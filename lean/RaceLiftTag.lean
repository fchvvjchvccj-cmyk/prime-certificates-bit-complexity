import RaceLiftResidue

/-! 头两位决定将 (n+1)/4 的哪一个进位带入余数自动机。 -/
namespace BitRace.PlusTrace.Lift.Read
open Replay

inductive Tag (B : ℕ) where
  | first
  | second (a : Bool)
  | rest (r : R B)
  deriving Fintype

variable {B : ℕ}

def advance : Tag B → Bool → Tag B
  | .first, a => .second a
  | .second a, b => .rest (small B (a && b).toNat)
  | .rest r, b => .rest (step r b)

def output : Tag B → ℕ
  | .rest r => depth B r.val
  | _ => depth B 0

theorem more (x : Bits) (r : R B) :
    x.foldl advance (.rest r) = Tag.rest (x.foldl step r) := by
  induction x generalizing r with
  | nil => rfl
  | cons b x ih => exact ih (step r b)

theorem head (n : ℕ) (B : ℕ) :
    output (n.bits.foldl advance (.first : Tag B)) = depth B ((n+1)/4) := by
  by_cases ht : n < 2
  · interval_cases n <;> rfl
  have twoBits (a b : Bool) (m : ℕ) (he : n=Nat.bit a (Nat.bit b m)) :
      output (n.bits.foldl advance (.first : Tag B)) = depth B ((n+1)/4) := by
    have hh := he
    rw [Nat.bit_val,Nat.bit_val] at hh
    have h₁ : Nat.bit b m ≠ 0 := by rw [Nat.bit_val];cases a <;> simp only [Bool.toNat_true,Bool.toNat_false] at hh <;> omega
    rw [he,Nat.bits_append_bit _ _ (by simp [h₁]),Nat.bits_append_bit _ _ (by
      intro h;subst m;cases b <;> simp_all [Nat.bit_val])]
    simp only [List.foldl_cons,advance,more,output,fold]
    rw [← he,show (n+1)/4=(a && b).toNat+m by cases a <;> cases b <;> simp_all <;> omega]
    exact depth_eq ((Nat.mod_modEq _ (3^B)).add_right m)
  have h (a : Bool) (m : ℕ) (hm : n=Nat.bit a m) :
      output (n.bits.foldl advance (.first : Tag B)) = depth B ((n+1)/4) := by
    rcases Nat.even_or_odd m with ⟨j,hj⟩|⟨j,hj⟩
    · exact twoBits a false j (by rw [hm,Nat.bit_val false];congr 1;simp;omega)
    · exact twoBits a true j (by rw [hm,Nat.bit_val true];congr 1)
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · exact h false m (by rw [Nat.bit_val];simp;omega)
  · exact h true m (by rw [Nat.bit_val];simp;omega)

end BitRace.PlusTrace.Lift.Read

import BitRace.Replay.StretchFamily

/-! Recover the exact number of limbs without being told the bit length.
The highest nonzero digit of 4n identifies the highest row in the original
frame, including a zero modulus digit when the guard bits spill. -/
namespace BitRace.PowerClass.Stretch.Trim

variable {K m u J N n x : ℕ}

structure Format (K m u : ℕ) where
  read : Column m → Block K
  write : Block K → Block K → Column u

inductive Holds (D : Format K m u) : ℕ → ℕ → List (Column m) → Prop where
  | nil (n : ℕ) : Holds D 0 n []
  | cons {n N : ℕ} {z : Column m} {zs : List (Column m)}
      (head : D.read z = low K n)
      (tail : Holds D N (n/2^K) zs) :
      Holds D (N+1) n (z :: zs)

theorem Holds.length {D : Format K m u} {cs : List (Column m)}
    (s : Holds D N n cs) : cs.length = N := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def frame (D : Format K m u) : ℕ → ℕ → ℕ → List (Column u)
  | 0, _, _ => []
  | J+1, n, x => D.write (low K n) (low K x) :: frame D J (n/2^K) (x/2^K)

theorem frame_length (D : Format K m u) (J n x : ℕ) : (frame D J n x).length = J := by
  induction J generalizing n x with
  | zero => rfl
  | succ J ih => exact congrArg Nat.succ (ih _ _)

def carry (a : Block K) (c : Fin 4) : Fin 4 :=
  ⟨(4*a.val + c.val) / 2^K, by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have := a.isLt
    have := c.isLt
    omega⟩

def mark (a : Block K) (c : Fin 4) := decide (0 < (4*a.val+c.val) % 2^K)

theorem carry_eq (K n : ℕ) (c : Fin 4) :
    4*(n / 2^K) + (carry (low K n) c).val = (4*n+c.val)/2^K := by
  have eq : 4*n+c.val=4*(n%2^K)+c.val+2^K*(4*(n/2^K)) := by
    calc
      _ = 4*(n%2^K + 2^K*(n/2^K))+c.val := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.add_comm]
  rfl

theorem mark_eq (K n : ℕ) (c : Fin 4) :
    mark (low K n) c = decide (0 < (4*n+c.val)%2^K) := by
  have eq : 4*n+c.val=4*(n%2^K)+c.val+2^K*(4*(n/2^K)) := by
    calc
      _ = 4*(n%2^K + 2^K*(n/2^K))+c.val := by rw [Nat.mod_add_div]
      _ = _ := by ring
  simp only [mark,low,eq,Nat.add_mul_mod_self_left]
  rfl

abbrev State (K : ℕ) := Fin 4 × Block K

def back (D : Format K m u) : Rule (State K) m u := fun s z =>
  let d := D.read z
  ((carry d s.1,low K 0),mark d s.1,D.write d s.2)

def fit (K J n : ℕ) (c : Fin 4) : Prop :=
  (2^K)^(J-1) ≤ 4*n+c.val ∧ 4*n+c.val < (2^K)^J

/-- This is exactly the limb count used before the batch. -/
theorem bits_fit (hk : 0 < K) (hn : 0 < n) : fit K ((n.size+K+1)/K) n 0 := by
  let J := (n.size+K+1)/K
  have _lower : 1 ≤ J := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have ml : K*J ≤ n.size+K+1 := Nat.mul_div_le _ _
  have mod := Nat.mod_add_div (n.size+K+1) K
  have md := Nat.mod_lt (n.size+K+1) hk
  have up : n.size+2 ≤ K*J := by unfold J;omega
  have lo : K*(J-1) ≤ (n.size-1)+2 := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have lowN := Nat.lt_size.mp (show n.size-1<n.size from Nat.sub_lt (Nat.size_pos.mpr hn) (by decide))
  have highN := Nat.lt_size_self n
  constructor
  · rw [← pow_mul]
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) lo)
    rw [pow_add]
    change 2^(n.size-1)*4 ≤ 4*n+0
    omega
  · rw [← pow_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) up)
    rw [pow_add]
    change 4*n+0 < 2^n.size*4
    omega

theorem next_fit {c : Fin 4} (h : fit K (J+2) n c) : fit K (J+1) (n/2^K) (carry (low K n) c) := by
  unfold fit at *
  rw [carry_eq,Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
  change (2^K)^J*2^K ≤ 4*n+c.val ∧ 4*n+c.val < (2^K)^(J+1)*2^K
  rw [← pow_succ,← pow_succ]
  exact h

end BitRace.PowerClass.Stretch.Trim

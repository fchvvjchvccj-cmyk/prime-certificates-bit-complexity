import LatticeSweep

/-! 每个比较式只用常量范围的进位。负数使用低位余数与有符号高部。 -/
namespace BitRace.LatticeEnd

def form : List ℤ → ℤ
  | [] => 0
  | a::l => a + 2*form l

def carry : ℤ → List ℤ → ℤ
  | c, [] => c
  | c, a::l => carry ((c+a)/2) l

def emit : ℤ → List ℤ → List ℤ
  | _, [] => []
  | c, a::l => (c+a)%2 :: emit ((c+a)/2) l

theorem affineScan (c : ℤ) (l : List ℤ) :
    c + form l = form (emit c l) + 2^l.length * carry c l := by
  induction l generalizing c with
  | nil => simp [form,carry,emit]
  | cons a l ih =>
    simp only [form,carry,emit,List.length_cons,pow_succ]
    have eq : (c+a)%2+2*((c+a)/2)=c+a := by omega
    linear_combination 2 * ih ((c+a)/2) - eq

theorem encodedRange (c : ℤ) (l : List ℤ) :
    0 ≤ form (emit c l) ∧ form (emit c l) < 2^l.length := by
  induction l generalizing c with
  | nil => simp [form,emit]
  | cons a l ih =>
    simp only [emit,form,List.length_cons,pow_succ]
    have h := ih ((c+a)/2)
    omega

theorem finiteCarry (c H : ℤ) (l : List ℤ) (start : |c| ≤ H)
    (digits : ∀ a ∈ l, |a| ≤ H) : |carry c l| ≤ H := by
  induction l generalizing c with
  | nil => exact start
  | cons a l ih =>
    apply ih
    · have h := abs_le.mp (digits a (by simp))
      rw [abs_le] at start ⊢
      omega
    · exact fun d hd => digits d (by simp [hd])

theorem signedGuard (c hi : ℤ) (l : List ℤ) :
    (c + form l + 2^l.length * hi < 0 ↔ carry c l + hi < 0) := by
  rw [affineScan,add_assoc,← mul_add]
  have r := encodedRange c l
  constructor
  · intro h
    by_contra! hh
    exact (not_le_of_gt h) (add_nonneg r.1 (mul_nonneg (by positivity) hh))
  · intro h
    have a := mul_le_mul_of_nonneg_left (show carry c l + hi ≤ -1 by omega)
      (show (0:ℤ) ≤ 2^l.length by positivity)
    linarith

theorem qDigit (q e B C : ℤ) (bit : e=0 ∨ e=1) :
    (2*q+e)*B=2*(q*B)+e*B ∧
    (2*q+e)^2*C=4*(q^2*C)+4*e*(q*C)+e*C := by
  rcases bit with rfl|rfl <;> constructor <;> ring

theorem prefixStep (A B H T r q e : ℤ) (inv : T*A=q*(B*H)+r)
    (rem : 0 ≤ r ∧ r < B*H) (bit : e=if 2*r < B*H then 0 else 1) :
    2*T*A=(2*q+e)*(B*H)+(2*r-e*(B*H)) ∧
    0 ≤ 2*r-e*(B*H) ∧ 2*r-e*(B*H) < B*H := by
  constructor
  · linear_combination 2*inv
  · split at bit <;> subst e <;> simp only [zero_mul,one_mul] <;> omega

theorem roundHalf (A B H r q : ℤ) (hp : 0 < H)
    (inv : H*A=q*(B*H)+r) (rem : 0 ≤ r ∧ r < B*H) :
    |2*(A-(if 2*r ≤ B*H then q else q+1)*B)| ≤ B := by
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  have h : A*H=q*B*H+r := by linear_combination inv
  split <;> rw [abs_le] <;> constructor <;> nlinarith

end BitRace.LatticeEnd

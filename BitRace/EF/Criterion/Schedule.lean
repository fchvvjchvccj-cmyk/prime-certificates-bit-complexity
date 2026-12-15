import BitRace.EF.Criterion.Binary
import BitRace.EF.Criterion.Align

/-! 高位在前的平方乘运算带。每个动作固定读取两位，终止标志一位。
    运算带在工作栈上，不从证书读取。 -/

namespace BitRace.EF.Criterion.Mont

open Binary

def ops (v : ℕ) : Bits :=
  if v < 2 then [] else ops (v/2) ++ (if v % 2 = 0 then [false] else [false,true])
termination_by v
decreasing_by omega

def tape : Bits → Bits → Bits
  | [], l => false :: l
  | op::rest, l => true :: op :: tape rest l

theorem tape_size (z l : Bits) : (tape z l).length = 2*z.length+1+l.length := by
  induction z with
  | nil => simp [tape,Nat.add_comm]
  | cons y z ih => simp only [tape,List.length_cons,ih]; omega

def advance (v : ℕ) (op : Bool) := if op then v+1 else v+v
def exponent (v : ℕ) (z : Bits) := z.foldl advance v

theorem ops_spec {v : ℕ} (hv : 0 < v) :
    exponent 1 (ops v) = v ∧ (ops v).length = calls v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hl : v < 2
    · obtain rfl : v = 1 := by omega
      rw [ops,calls,compute]
      simp [exponent]
    obtain ⟨he,hc⟩ := ih (v/2) (by omega) (by omega)
    have ht : calls v = calls (v/2) + 1 + v%2 := by
      unfold calls
      rw [compute,ite_eq_right hl]
      split <;> simp only <;> omega
    unfold exponent at he ⊢
    rw [ops,ite_eq_right hl,List.foldl_append,he,List.length_append,hc,ht]
    split <;> simp only [List.foldl_cons,List.foldl_nil,List.length_cons,List.length_nil,
      advance, Bool.false_eq_true,ite_false,ite_true] <;> omega

variable {n K N z B a v t : ℕ}

def Represents (K N n a v z : ℕ) : Prop := z ≡ a^v * (2^K)^N [MOD n]

theorem next_rep (op : Bool) (ho : Odd n)
    (hz : Represents K N n a v z) (hB : Represents K N n a 1 B)
    (ht : (2^K)^N*t ≡ z * operand op z B [MOD n]) :
    Represents K N n a (advance v op) t := by
  have hc := ((Nat.coprime_two_right.mpr ho).pow_right K).pow_right N
  apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
  apply ht.trans
  cases op
  · apply (Nat.ModEq.mul hz hz).trans
    simp only [advance, Bool.false_eq_true, ite_false,pow_add]
    exact congrArg (· % n) (by ring)
  · apply (Nat.ModEq.mul hz hB).trans
    simp only [advance, ite_true, pow_succ]
    exact congrArg (· % n) (by ring)

end BitRace.EF.Criterion.Mont

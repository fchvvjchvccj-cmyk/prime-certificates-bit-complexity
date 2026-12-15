import RaceStreamLimit

/-! 对已经读入的高位前缀 u，同时维护 M u^j 的规范剩余类。
    M 可以预先吸收当前窗口的底数修正项。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Finset

abbrev Row (m : ℕ) := Fin (m+1) → ℕ

variable {m n : ℕ}

def get (r : Row m) (k : ℕ) := r ⟨min k m,by omega⟩

def coeff (j k d : ℕ) := 2^k*d^(j-k)*j.choose k

def dot (r : Row m) (d : Bool) (j : Fin (m+1)) :=
  ∑ k ∈ range (j.val+1), get r k * coeff j.val k d.toNat

def nextRow (n : ℕ) (r : Row m) (d : Bool) : Row m :=
  fun j => dot r d j % n

def init (m n M : ℕ) : Row m := fun j => if j.val=0 then M%n else 0

def rows (m n M : ℕ) : Bits → Row m
  | [] => init m n M
  | d::xs => nextRow n (rows m n M xs) d

def Valid (n M u : ℕ) (r : Row m) : Prop :=
  ∀ j, r j<n ∧ (r j : ZMod n)=(M:ZMod n)*(u:ZMod n)^j.val

theorem coefficients (j d : ℕ) :
    (∑ k ∈ range (j+1), coeff j k d)=(2+d)^j := by
  rw [add_pow]
  rfl

theorem bounded {M u : ℕ} {r : Row m} (h : Valid n M u r)
    (d : Bool) (j : Fin (m+1)) : dot r d j < n*3^m := by
  have hn := (h j).1
  have h₁ : (2+d.toNat)^j.val ≤ 3^m :=
    (Nat.pow_le_pow_left (by cases d <;> decide : 2+d.toNat≤3) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ ∑ k ∈ range (j.val+1), (n-1)*coeff j.val k d.toNat :=
      sum_le_sum fun k _ => Nat.mul_le_mul_right _ (by
        unfold get
        exact Nat.le_sub_one_of_lt (h _).1)
    _ = (n-1)*(2+d.toNat)^j.val := by rw [←mul_sum,coefficients]
    _ ≤ (n-1)*3^m := Nat.mul_le_mul_left _ h₁
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem step {M u : ℕ} {r : Row m} (h : Valid n M u r) (d : Bool) :
    Valid n M (d.toNat+2*u) (nextRow n r d) := by
  intro j
  refine ⟨Nat.mod_lt _ (by have := (h j).1;omega),?_⟩
  rw [nextRow,ZMod.natCast_mod,dot,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,
    add_comm (d.toNat:ZMod n),add_pow,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hl : k ≤ m := by have := mem_range.mp hk;omega
  rw [Nat.cast_mul,get,(h _).2]
  simp only [coeff,Nat.cast_mul,Nat.cast_pow,min_eq_left hl,mul_pow]
  ring

theorem valid (m M : ℕ) (hn : 0<n) (xs : Bits) :
    Valid n M (Duo.read xs) (rows m n M xs) := by
  induction xs with
  | nil =>
    intro j
    simp only [rows,init,Duo.read]
    split
    next h => exact ⟨Nat.mod_lt _ hn,by rw [h,pow_zero,mul_one,ZMod.natCast_mod]⟩
    next h => simp [zero_pow h,hn]
  | cons d xs ih => exact step ih d

theorem small (m M : ℕ) (hn : 0<n) (xs : Bits) (d : Bool) (j : Fin (m+1)) :
    (dot (rows m n M xs) d j).size ≤ n.size+(3^m : ℕ).size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (bounded (valid m M hn xs) d j).trans_le
    (Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.lt_size_self _).le)

end BitRace.PlusTrace.Turn.Stream

import BitRace.Replay.LogCoins

/-! 两层循环的精确树。行长从二进制位数的位数递减到零，终行另发一位。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

variable {C : ℕ} {S : Type} {L : S → Cmd S} {q : S}
  {a b u : Bits} {tree : Tree}
variable {W : Bits → ℕ} {A : Bits → Bool} {d t : ℕ}

def stretch (C i j : ℕ) := j*(4+4*C+4*i)+2*j*j

theorem row (i j : ℕ)
    (r : ∀ {b' W' A'}, Finish L q a b' d W' A' →
      Draw (table C L q) (.inl .row) [] (top (i+j) 0 a) b' d t W' A')
    (h : Finish L q a b (d+2*C*j) W A) :
    Draw (table C L q) (.inl .row) [] (top i j a) b (d+2*C*j) (stretch C i j+t) W A := by
  induction j generalizing i b W A with
  | zero =>
    simp only [stretch,mul_zero,zero_mul,zero_add,add_zero] at *
    exact r h
  | succ j ih =>
    rw [show d+2*C*(j+1)=d+2*C*j+2*C by ring] at h ⊢
    rw [show stretch C i (j+1)+t=6+4*i+(2*(2*C)+(stretch C (i+1) j+t)) by
      unfold stretch; ring]
    refine (cell _ _ _ _).draw ?_
    apply coins (2*C) (Nat.lt_succ_self _)
    intro z len
    apply ih (i+1) _ (h.extend z len)
    rw [show i+1+j=i+(j+1) by omega]
    exact r

def amount (C s : ℕ) := 1+C*s*(s+1)

def bill (C : ℕ) : ℕ → ℕ
  | 0 => 10
  | s+1 => stretch C 0 (s+1) + (7+4*(s+1)+bill C s)

theorem grid (C s : ℕ) (h : Finish L q a b (amount C s) W A) :
    Draw (table C L q) (.inl .row) [] (top 0 s a) b (amount C s) (bill C s) W A := by
  induction s generalizing b W A with
  | zero => exact close C h
  | succ s ih =>
    rw [show amount C (s+1)=amount C s+2*C*(s+1) by unfold amount;ring] at h ⊢
    rw [bill]
    refine row 0 (s+1) ?_ h
    intro b' W' A' g
    rw [zero_add]
    exact (nextRow _ _ _).draw (ih g)

def width (C b : ℕ) := amount C b.size
def fee (C b : ℕ) := passes b+(2*b.size+7)+bill C b.size

theorem all (C n : ℕ) (h : ∀ z : Bits, z.length=width C n.size →
    Runs L q [] n.bits.reverse (Marked.base z).bits.reverse (TwoTests.ticks (W z) (A z))) :
    Draw (table C L q) (.inl .input) n.bits [] [] (width C n.size) (fee C n.size) W A := by
  refine (boot n).draw (grid C n.size.size ?_)
  intro z len
  simpa only [Marked.bits,bottom] using h z len

end BitRace.Focus.Sample

import tools.e3.ClockLoad
namespace BitRace.Replay.Composite.Clock
open Columns Finset

open ForceLoop
def wide := 9*16384+2
def frame (b : ℕ) := (wide+1)*cols b+1
def trip (b : ℕ) := sweepTime wide (cols b)+2
def step (b : ℕ) := 18*cols b*trip b
def setup (b : ℕ) := b+1+(wide+1)*cols b
def extra (b : ℕ) := setup b+25
def base (b : ℕ) : ℚ := 2*(b:ℚ)^2/3

theorem price (b : ℕ) : 16*step b = 4*frame b*(288*cols b) := by
  unfold step frame trip sweepTime
  ring

theorem ratio (b : ℕ) : 243*base b ≤ 4096*step b := by
  have h : b ≤ 16384*cols b := by unfold cols;omega
  have a : 243*(2*b^2) ≤ 3*4096*step b := by
    unfold step trip sweepTime wide
    linarith only [Nat.mul_le_mul h h,Nat.zero_le (cols b),Nat.zero_le ((cols b)^2)]
  have c : (243:ℚ)*(2*(b:ℚ)^2) ≤ 3*4096*step b := by exact_mod_cast a
  unfold base
  linarith

theorem bounds {b : ℕ} (hb : 2097152 ≤ b) :
    20*(16*step b) ≤ 13*b^2 ∧ 64*extra b ≤ b^2 ∧
    extra b+16*step b < CM.V b ∧ base b < CM.U b := by
  have up : 128*16384*cols b ≤ 129*b+128 := by unfold cols;omega
  have h := Nat.mul_le_mul up up
  have g := Nat.mul_le_mul hb (le_refl b)
  have a : 20*(16*step b) ≤ 13*b^2 := by
    unfold step trip sweepTime wide
    linarith only [up,h,g,hb,Nat.zero_le (cols b)]
  have e : 64*extra b ≤ b^2 := by
    unfold extra setup wide
    linarith only [up,g,hb]
  have y := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have z : 2*b^2 < 3*CM.U b := by have := CM.V_le_U b;omega
  refine ⟨a,e,by omega,?_⟩
  have : (2:ℚ)*(b:ℚ)^2 < 3*CM.U b := by exact_mod_cast z
  unfold base
  linarith

variable {Q : Type} (P : Core Q wide) (enc : Bits → Row wide)
def rows (n : ℕ) := chunks enc [true] n.bits []
theorem length (n : ℕ) : (rows enc n).length=cols n.size := by
  rw [rows,count_chunks _ _ _ _ (by decide),Nat.size_eq_bits_len,List.length_nil,
    List.length_singleton,cols]
  omega

def history (n : ℕ) := observe P (288*cols n.size) P.initial (rows enc n)
def tree (n : ℕ) := pad (setup n.size) (draw (body P (rows enc n)) 12 0)
def plan : Plan (Place Q wide) where
  K := program P enc
  start := .rd ⟨[true],by decide⟩
  tree := tree P enc
  runs n := by
    have r := load P enc [true] n.bits [] (by decide)
    have e : n.bits.length+1+(wide+1)*(([true].length+n.bits.length)/16384+1)=setup n.size := by
      rw [setup,cols,Nat.size_eq_bits_len,List.length_singleton]
      congr 2
      omega
    rw [e] at r
    exact r

theorem clipped (a k : ℕ) (p : Play) (z : Bits) :
    (clip a p k).time z ≤ k*(a+2)+1 := by
  induction p generalizing k z with
  | leaf v => simp [clip,Tree.time]
  | ask l r il ir =>
    cases k with
    | zero => simp [clip,Tree.time]
    | succ k =>
      rw [clip,time,Nat.succ_mul]
      cases z with
      | nil => rw [Tree.time];omega
      | cons d z =>
        specialize il k z
        specialize ir k z
        cases d <;> rw [Tree.time] <;> omega

theorem drawn {F : ℕ → Tree} (k i t : ℕ) (ok : ∀ j, i ≤ j → j < i+2^k → ∀ z, (F j).time z ≤ t)
    (z : Bits) : (draw F k i).time z ≤ k+t := by
  induction k generalizing i z with
  | zero => exact (ok i le_rfl (by simp) z).trans (by omega)
  | succ k ih =>
    rw [draw]
    rw [pow_succ] at ok
    cases z with
    | nil => rw [Tree.time];omega
    | cons d z =>
      cases d
      · rw [Tree.time];have := ih i (fun j x y => ok j x (by omega)) z;omega
      · rw [Tree.time];have := ih (i+2^k) (fun j x y => ok j (by omega) (by omega)) z;omega

theorem all_words (n : ℕ) (c : Bits) :
    ((plan P enc).tree n).time c + 1 ≤ setup n.size+14+16*step n.size := by
  change (tree P enc n).time c + 1 ≤ _
  rw [tree,time]
  have t : ∀ j, 0 ≤ j → j < 0+2^12 → ∀ z, (body P (rows enc n) j).time z ≤ 16*step n.size+1 := by
    intro j _ hj z
    apply (clipped _ _ _ _).trans
    rw [length,step,← mul_assoc 16]
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (range_pick j hj).2))
  have := drawn _ _ _ t c
  omega

end BitRace.Replay.Composite.Clock

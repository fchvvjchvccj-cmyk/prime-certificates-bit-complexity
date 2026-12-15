import BitRace.Replay.LogCount

/-! 把二进制计数器转换成一元行长，在行内只搬运已经过的列。每次转移都还原此前的选择串。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

variable {C : ℕ} {S : Type} {L : S → Cmd S} {q : S}
  {a b u : Bits} {tree : Tree}

theorem unary (a b : Bits) :
    Skip C L q .count [] a b .cut [] (band b.length a) [] (2*b.length+1) := by
  induction b generalizing a with
  | nil =>
    intro t r
    exact .getB rfl r
  | cons v b ih =>
    rw [List.length_cons,← band_end,show 2*(b.length+1)+1=2+(2*b.length+1) by omega]
    have h : Skip C L q .count [] a (v::b) .count [] (true::a) b 2 := by
      intro t r
      exact .getB rfl (.putA rfl r)
    exact h.trans (ih _)

def top (i j : ℕ) (a : Bits) := band i (false::band j (false::a))
def bottom : Bits := [false,true,true]

theorem mark (a b : Bits) :
    Skip C L q .input [] a b .row [] (top 0 b.length a) bottom (2*b.length+7) := by
  have h : Skip C L q .input [] a b .count [] (false::a) b 2 := by
    intro t r
    exact .read rfl (.putA rfl r)
  rw [show 2*b.length+7 = 2+(2*b.length+1)+4 by omega]
  refine (h.trans (unary _ _)).trans ?_
  intro t r
  exact .putA rfl (.putB rfl (.putB rfl (.putB rfl r)))

theorem boot (n : ℕ) :
    Skip C L q .input n.bits [] [] .row [] (top 0 n.size.size n.bits.reverse) bottom
      (passes n.size+(2*n.size.size+7)) := by
  have h := intake (C := C) (L := L) (q := q) n.bits [] 0
  simp only [List.append_nil,zero_add,Nat.size_eq_bits_len,passes,Nat.sub_zero] at h
  have g := mark (C := C) (L := L) (q := q) n.bits.reverse n.size.bits
  rw [Nat.size_eq_bits_len] at g
  exact h.trans g

theorem move (i : ℕ) (a b : Bits) :
    Skip C L q .move [] (band i (false::a)) b .test [] a (band i b) (2*i+1) := by
  induction i generalizing b with
  | zero =>
    intro t r
    exact .getA rfl r
  | succ i ih =>
    rw [band_succ,← band_end i b,show 2*(i+1)+1=2+(2*i+1) by omega]
    have h : Skip C L q .move [] (true::band i (false::a)) b
        .move [] (band i (false::a)) (true::b) 2 := by
      intro t r
      exact .getA rfl (.putB rfl r)
    exact h.trans (ih _)

theorem back (v : Bool) (i : ℕ) (a b : Bits) :
    Skip C L q (.back v) [] a (band i (false::b))
      (if v then go (Fin.last (2*C)) else .dropOne) [] (band i a) b (2*i+1) := by
  induction i generalizing a with
  | zero =>
    intro t r
    exact .getB rfl r
  | succ i ih =>
    rw [band_succ,← band_end i a,show 2*(i+1)+1=2+(2*i+1) by omega]
    have h : Skip C L q (.back v) [] a (true::band i (false::b))
        (.back v) [] (true::a) (band i (false::b)) 2 := by
      intro t r
      exact .getB rfl (.putA rfl r)
    exact h.trans (ih _)

theorem forward (i j : ℕ) (a b : Bits) :
    Skip C L q .row [] (top i j a) b .test []
      (band j (false::a)) (band i (false::b)) (2*i+2) := by
  have h : Skip C L q .row [] (top i j a) b .move [] (top i j a) (false::b) 1 := by
    intro t r
    exact .putB rfl r
  rw [show 2*i+2=1+(2*i+1) by omega]
  exact h.trans (move _ _ _)

theorem cell (i j : ℕ) (a b : Bits) :
    Skip C L q .row [] (top i (j+1) a) b (go (Fin.last (2*C))) []
      (top (i+1) j a) b (6+4*i) := by
  have h : Skip C L q .test [] (band (j+1) (false::a)) (band i (false::b))
      (.back true) [] (true::false::band j (false::a)) (band i (false::b)) 3 := by
    rw [band_succ]
    intro t r
    exact .getA rfl (.putA rfl (.putA rfl r))
  rw [show 6+4*i=2*i+2+3+(2*i+1) by omega]
  have g := back (C := C) (L := L) (q := q) true i (true::false::band j (false::a)) b
  rw [band_end] at g
  exact ((forward _ _ _ _).trans h).trans g

theorem endRow (i : ℕ) (a b : Bits) :
    Skip C L q .row [] (top i 0 a) b .dropOne [] (band i (false::a)) b (5+4*i) := by
  have h : Skip C L q .test [] (band 0 (false::a)) (band i (false::b))
      (.back false) [] (false::a) (band i (false::b)) 2 := by
    intro t r
    exact .getA rfl (.putA rfl r)
  rw [show 5+4*i=2*i+2+2+(2*i+1) by omega]
  exact ((forward _ _ _ _).trans h).trans (back false _ _ _)

theorem nextRow (i : ℕ) (a b : Bits) :
    Skip C L q .row [] (top (i+1) 0 a) b .row [] (top 0 i a) b (7+4*(i+1)) := by
  rw [show 7+4*(i+1)=5+4*(i+1)+2 by omega]
  refine (endRow _ _ _).trans ?_
  rw [band_succ]
  intro t r
  exact .getA rfl (.putA rfl r)

end BitRace.Focus.Sample

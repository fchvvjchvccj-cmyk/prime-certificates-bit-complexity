import BitRace.Replay.ProjCheck
import BitRace.Replay.ProjSupply
import BitRace.Replay.ProjBias

/-! Count the actual slots for unequal coefficient widths.
The larger width does not need to be paid twice. -/
namespace BitRace.PowerClass.Degree.Projective
open Finset Replay EF.Criterion.Sweep Shift.Packed Shift.Cyclic
variable {h B a b w N K : ℕ} [NeZero h]

def size (h a b : ℕ) := a+b+h.size+3

omit [NeZero h] in
theorem headroom :
    h*((2*2^a)*(2*2^b))+1 < 2^size h a b := by
  have v := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self h)
    (by positivity : 0<(2*2^a)*(2*2^b))
  rw [size,pow_add,pow_add,pow_add]
  have lo : 0<2^h.size*((2*2^a)*(2*2^b)) := by positivity
  nlinarith only [v,lo]

theorem bound (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ 2*2^a) (sy : ∀ i, y i ≤ 2*2^b)
    (j : ZMod h) : cyc x y j ≤ h*((2*2^a)*(2*2^b)) := by
  unfold cyc
  exact (sum_le_sum (s:=univ) (f:=fun i => x i*y (j-i)) (g:=fun _ => (2*2^a)*(2*2^b))
    (fun i _ => Nat.mul_le_mul (sx i) (sy (j-i)))).trans_eq
      (by rw [sum_const,card_univ,ZMod.card,smul_eq_mul])

theorem fits_packed (x : ZMod h → ℕ) (small : ∀ i, x i+1 < B) :
    pack B x < B^h-1 := by
  rw [labelled]
  exact strict (NeZero.pos h) (fun _ _ => small _)

theorem exact (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ 2*2^a) (sy : ∀ i, y i ≤ 2*2^b)
    (wide : size h a b ≤ w) :
    pack (2^w) x * pack (2^w) y % ((2^w)^h-1) = pack (2^w) (cyc x y) := by
  have top := (headroom (h:=h) (a:=a) (b:=b)).trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  have sm := fits_packed (cyc x y) (B:=2^w)
    (fun i => (Nat.succ_le_succ (bound x y sx sy i)).trans_lt top)
  exact (show _ = pack (2^w) (cyc x y) % ((2^w)^h-1) from
    multiply (by positivity : 0<2^w) x y).trans (Nat.mod_eq_of_lt sm)

theorem machine {S : Type} {P : S → Cmd S} {s : S} {u l r : Bits} {tree : Tree}
    (e : Cell K ≃ Column (span K)) (hk : 0<K) (len : 2≤N) (align : w*h=K*N)
    (x y : ZMod h → ℕ) (sx : ∀ i, x i ≤ 2*2^a) (sy : ∀ i, y i ≤ 2*2^b)
    (wide : size h a b ≤ w)
    (next : Runs P s u (stack (strip e N (pack (2^w) x) (pack (2^w) y)
        (pack (2^w) (cyc x y)) 1) l) r tree) :
    Runs (Output.program e P s) (Output.beginAt K) u
      (stack (strip e N (pack (2^w) x) (pack (2^w) y) 0 1) l) r
      (timed (Output.charge K N) tree) := by
  have eq : (2^w)^h=(2^K)^N := by rw [← pow_mul,align,pow_mul]
  have ax : 2^(a+2) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by unfold size at wide;omega)
  have by' : 2^(b+2) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by unfold size at wide;omega)
  rw [pow_add] at ax by'
  have pos : 0<2^b := by positivity
  have low := Shift.Packed.small x (fun i => by have := sx i;have := pow_pos (by decide : 0 < (2:ℕ)) a;omega : ∀ i, x i < 2^w)
  have high := fits_packed y (by intro i;have := sy i;omega : ∀ i, y i+1 < 2^w)
  have calc' := Projective.exact x y sx sy wide
  rw [eq] at low high calc'
  apply Output.add_product e hk len low high (by positivity)
  rw [zero_add,calc']
  exact next

end BitRace.PowerClass.Degree.Projective


/-! Explicit digit bounds and two signed padded operands.
No unit is inverted in the slot test itself. -/
namespace BitRace.PowerClass.Degree.Projective
open Shift.Packed Shift.Cyclic
variable {n h : ℕ} [Fact h.Prime]

theorem data (hp : n.Prime) (cp : n.Coprime h) (many : 2 ≤ Lower.index n h) :
    ∃ (F : Piece n) (x y : ZMod h → ℕ), Pass h F ∧
      F.left.natDegree+F.right.natDegree=h.totient ∧ F.left.natDegree ≤ F.right.natDegree ∧
      F.right.natDegree ≤ F.left.natDegree+4*period n h ∧
      Represents F.left (2^bits n F.left.natDegree) x ∧
      Represents F.right (2^bits n F.right.natDegree) y ∧
      ∀ i, cyc x y i ≡ cyc x y 0 [MOD n] := by
  let : Fact n.Prime := ⟨hp⟩
  have ph : h.Prime := Fact.out
  obtain ⟨F,ok,_,le,bound,s,t⟩ := pair hp cp ph.one_lt many
  have len := targets ok
  have low : h.totient < h := by rw [Nat.totient_prime ph];have := ph.pos;omega
  obtain ⟨x,xp⟩ := s.encode (by omega : F.left.natDegree < h)
  obtain ⟨y,yq⟩ := t.encode (by omega : F.right.natDegree < h)
  exact ⟨F,x,y,ok,len,le,bound,xp,yq,(criterion xp yq len 0).mp ok.2.2.1⟩

theorem price13 :
    Output.charge 16384 (14*13) < Output.charge 16384 (17*13) := by decide +kernel

end BitRace.PowerClass.Degree.Projective

namespace BitRace.PowerClass.Degree.Projective
open Shift.Packed Shift.Cyclic

theorem selected {n h k : ℕ} [Fact h.Prime] (hp : n.Prime) (cp : n.Coprime h)
    (pos : 0 < k) (lt : k < Lower.index n h) (cop : k.Coprime (Lower.index n h)) :
    ∃ (F : Piece n) (x y : ZMod h → ℕ), Pass h F ∧
      F.left.natDegree=k*period n h ∧ F.left.natDegree+F.right.natDegree=h.totient ∧
      Represents F.left (2^bits n F.left.natDegree) x ∧
      Represents F.right (2^bits n F.right.natDegree) y ∧
      ∀ i, cyc x y i ≡ cyc x y 0 [MOD n] := by
  let : Fact n.Prime := ⟨hp⟩
  have ph : h.Prime := Fact.out
  obtain ⟨G,ok,sz⟩ := Degree.supply hp cp ph.one_lt lt.le cop
  have len : G.left.natDegree+G.right.natDegree=h.totient := by
    rw [← ok.1.1.natDegree_mul ok.1.2.1,ok.1.2.2,Polynomial.natDegree_cyclotomic]
  have small : h.totient < h := by rw [Nat.totient_prime ph];have := ph.pos;omega
  have d := live ph.pos cp
  have lo : 0 < G.left.natDegree := by rw [sz];exact Nat.mul_pos pos d
  have hi : 0 < G.right.natDegree := by
    have step := Nat.mul_lt_mul_of_pos_right lt d
    rw [← Degree.count cp ph.pos] at step
    omega
  obtain ⟨a,u,left⟩ := scale ok.1.1 lo
  obtain ⟨b,v,right⟩ := scale ok.1.2.1 hi
  obtain ⟨pass,eqA,eqB⟩ := rescale ok u v
  let F : Piece n := ⟨Polynomial.C a*G.left,Polynomial.C b*G.right⟩
  have la : F.left.natDegree=G.left.natDegree := eqA
  have lb : F.right.natDegree=G.right.natDegree := eqB
  have ta : Short (bits n F.left.natDegree) F.left := by rw [la];exact left
  have tb : Short (bits n F.right.natDegree) F.right := by rw [lb];exact right
  obtain ⟨x,xp⟩ := ta.encode (by omega : F.left.natDegree < h)
  obtain ⟨y,yq⟩ := tb.encode (by omega : F.right.natDegree < h)
  have total := targets pass
  exact ⟨F,x,y,pass,la.trans sz,total,xp,yq,(criterion xp yq total 0).mp pass.2.2.1⟩

theorem price17 :
    Output.charge 16384 (12*17)=8302701276 ∧
    Output.charge 16384 (15*17)=12935367672 ∧
    Output.charge 16384 (12*19)=10355372412 := by decide +kernel

end BitRace.PowerClass.Degree.Projective

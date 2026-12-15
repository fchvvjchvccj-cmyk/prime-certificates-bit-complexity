import tools.e3.ClockDyadic
namespace BitRace.Replay.Composite.ClockField
open BitRace.EF.Criterion Sweep Third
open LucasSweep (Codec)
open BitRace.Frame (buf buf_val val val_cons parts)

open Clock ForceLoop
set_option exponentiation.threshold 16384

def amount (i : ℕ) := min 362 (53*pick i)
theorem positive (i : ℕ) (hi : i < 4096) : 0 < amount i := by
  have := range_pick i hi
  unfold amount;omega

theorem cut (i n : ℕ) (hit : n ≡ 1 [MOD 2^363]) (l : Bits) :
    result (amount i) n l = true ↔ i < 2972 ∧ test n l = true := by
  have e := Clock.tail i 6
  rw [show h 6=2972 from by decide +kernel] at e
  rw [result,ite_eq_left hit,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_left
  intro _
  unfold amount
  omega

def overhead (b : ℕ) := 3*b+3*ForceLoop.width b+31
theorem limit (i b : ℕ) (hb : 2097152 ≤ b) (hi : i < 4096) :
    total b (amount i) + b + 25 ≤ overhead b + pick i*step b ∧
    64*overhead b ≤ b^2 ∧ overhead b + pick i*step b < CM.V b := by
  have u := range_pick i hi
  have y : 128*16384*cols b ≤ 129*b+128 := by unfold cols;omega
  have a : 64*overhead b ≤ b^2 := by
    unfold overhead ForceLoop.width
    linarith only [y,Nat.mul_le_mul hb (le_refl b),hb]
  have d : 53*(cols b*(196616*cols b+4)+2) ≤ step b := by
    have g : 1 ≤ cols b := by unfold cols;omega
    unfold step trip sweepTime wide
    nlinarith [Nat.mul_le_mul g g]
  have c := Nat.mul_le_mul_right (cols b*(196616*cols b+4)+2)
    (min_le_right 362 (53*pick i))
  have l := Nat.mul_le_mul_left (pick i) d
  have v := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
  have m := (bounds hb).1
  have j := Nat.mul_le_mul_right (step b) u.2
  refine ⟨?_,a,by omega⟩
  rw [formula,amount,overhead]
  linarith only [l,c]

abbrev Key := Fin 4096
abbrev Box := (Fin 13 × Key) ⊕ (Σ i : Key, Slot (amount i))
def port (i : Key) (s : Slot (amount i)) : Box := .inr ⟨i,s⟩
def atBit (k i : ℕ) : Box :=
  let j : Key := ⟨i%4096,by omega⟩
  if k=0 then port j first else .inl (⟨k%13,by omega⟩,j)

def codeAt (d : Codec 16384) : Box → Cmd Box
  | .inl (k,i) => .toss fun bit => atBit (k.val-1) (if bit then i.val+2^(k.val-1) else i.val)
  | .inr ⟨i,s⟩ => mapCmd (port i) (gate d (amount i) s)

variable (d : Codec 16384) (n : ℕ)
noncomputable def branchTree (i : ℕ) :=
  if hi : i < 4096 then (complete d n _ (positive i hi)).choose else Tree.halt false

theorem branch_ok (i : ℕ) (hi : i < 4096) :
    Runs (gate d (amount i)) first n.bits [] [] (branchTree d n i) ∧
    (∀ z, (branchTree d n i).time z ≤ total n.size (amount i)) ∧
    (∀ z, (branchTree d n i).accept z=true ↔ z.length=n.size ∧ result (amount i) n z=true) := by
  unfold branchTree
  split
  case isFalse h => contradiction
  simpa only [Nat.size_eq_bits_len] using (complete d n _ (positive i hi)).choose_spec

theorem path (k i : ℕ) (hk : k ≤ 12) (hi : i+2^k ≤ 4096) :
    Runs (codeAt d) (atBit k i) n.bits [] [] (draw (branchTree d n) k i) := by
  induction k generalizing i with
  | zero =>
    have l : i < 4096 := by simp at hi;omega
    simp only [atBit,Nat.mod_eq_of_lt l,ite_true,draw]
    rw [congrArg (fun j : Key => port j first) (show (⟨i%4096,by omega⟩:Key) = ⟨i,l⟩ from Fin.ext (Nat.mod_eq_of_lt l))]
    exact Third.embed (W:=codeAt d) (port ⟨i,l⟩) (fun _ => rfl) (branch_ok d n i l).1
  | succ k ih =>
    have l : i < 4096 := by have := Nat.two_pow_pos (k+1);omega
    simp only [draw,atBit,Nat.succ_ne_zero,ite_false]
    rw [pow_succ] at hi
    refine .toss (j:=fun b => atBit k (if b then i+2^k else i)) ?_
      (ih _ (by omega) (by simp;omega)) (ih _ (by omega) (by simp;omega))
    simp only [codeAt,Nat.mod_eq_of_lt (show k+1<13 by omega),Nat.mod_eq_of_lt l,Nat.add_sub_cancel]

noncomputable def trial : Plan Box where
  K := codeAt d
  start := atBit 12 0
  tree n := draw (branchTree d n) 12 0
  runs n := path d n 12 0 le_rfl (by decide)

theorem short (hb : 2097152 ≤ n.size) (c : Bits) :
    ((trial d).tree n).time c+1 < CM.V n.size := by
  let b := n.size
  have l : ∀ i, 0 ≤ i → i < 0+2^12 → ∀ z, (branchTree d n i).time z ≤ CM.V b - 14 := by
    intro i _ hi z
    have h := (branch_ok d n i hi).2.1 z
    have a := limit i b hb hi
    unfold b at *
    omega
  have r := drawn _ _ _ l c
  have v := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  change (draw (branchTree d n) 12 0).time c+1 < CM.V b
  have t : 14 ≤ CM.V b := by
    unfold b
    have := Nat.mul_le_mul hb hb
    have z : 2097152^2 ≤ n.size^2 := by simpa only [pow_two] using this
    omega
  omega

theorem frozen_gate :
    ∃ k, ∃ e : Replay.Addr Box ≃ Fin (k+1), e (active (trial d).start) = 0 ∧
    ∀ n : ℕ, 2097152 ≤ n.size → ∀ c, ∃ j < CM.V n.size, ∀ u,
      BitRace.run k ((trial d).machine e).ver false n c u =
        if j ≤ u then some (((trial d).tree n).accept c,[]) else none := by
  obtain ⟨k,e,h⟩ := addresses (trial d).start
  exact ⟨k,e,h,fun n hb c => ⟨_,short d n hb c,(trial d).ver_fuel e h n c⟩⟩

end BitRace.Replay.Composite.ClockField

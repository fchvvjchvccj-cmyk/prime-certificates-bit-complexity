import BitRace.Replay.TriStart

/-! The low-first representation uniquely determines both gaps. Adapted from the joint repository at R0010,
StridePlan, StrideNumber and StrideExact under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}

def erase (cs : List (Column 2)) := cs.map (fun c => col c.val.head! true)

theorem erase_reduce (t : ℕ) (xs : Rows) :
    erase (tape (reduce t xs)) = erase (tape xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have row_eq (w : Bits) (v : Bool) :
        erase (data (w,v)) = List.replicate w.length (col false true) ++ [col true true] := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.length_cons,List.replicate_succ,List.cons_append,← ih]
        rfl
    have ap (row : Row) (xs : Rows) :
        erase (tape (row::xs)) = erase (data row) ++ erase (tape xs) := by
      simp [erase,tape]
    rw [reduce,ap,ap,ih,row_eq,row_eq,(thin_size w 0).1]

theorem clean_size (j : ℕ) (xs : Rows) :
    let ys := (reduce 0)^[j] xs
    (tape ys).length = (tape xs).length ∧ erase (tape ys) = erase (tape xs) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(reduce_info _ 0).1.trans ih.1,(erase_reduce ..).trans ih.2⟩

def raw : List ℕ → ℕ
  | [] => 1
  | g::gs => 2^(g+1)*raw gs+1

def seedRows (gs : List ℕ) : Rows := gs.map (fun g => (List.replicate g true,true))
def feed (n : ℕ) := n.bits.tail.map (fun b => col b true)

theorem parse (hn : Odd n) : ∃ gs, n = raw gs := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m,rfl⟩ := hn
    by_cases eq : m=0
    · exact ⟨[],by rw [eq];rfl⟩
    obtain ⟨k,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd eq
    have le : w ≤ m := e ▸ Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨xs,rfl⟩ := ih w (by omega) odd
    exact ⟨k::xs,by rw [raw,e,pow_succ];ring⟩

theorem leading (g : ℕ) (hn : 0 < n) :
    (2^g*n).bits = List.replicate g false ++ n.bits := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ',mul_assoc,Nat.bit0_bits _ (by positivity),ih,List.replicate_succ]
    rfl

theorem binary (gs : List ℕ) :
    0 < raw gs ∧ (raw gs).bits = true :: (gs.flatMap (fun g => List.replicate g false ++ [true])) := by
  induction gs with
  | nil => exact ⟨by decide,rfl⟩
  | cons g gs ih =>
    rw [raw,pow_succ',mul_assoc,Nat.bit1_bits,leading g ih.1,ih.2,List.flatMap_cons,List.append_assoc]
    exact ⟨by omega,rfl⟩

theorem rows_eq (gs : List ℕ) :
    tape (seedRows gs) = feed (raw gs) ∧ erase (tape (seedRows gs)) = feed (raw gs) ∧
    lens (seedRows gs) = gs ∧ marks (seedRows gs) = gs.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons g gs ih =>
    have ext : feed (raw (g::gs)) =
        List.replicate g (col false true) ++ [col true true] ++ feed (raw gs) := by
      simp [feed,(binary _).2]
    have eq : tape (seedRows (g::gs)) =
        List.replicate g (col false true) ++ [col true true] ++ tape (seedRows gs) := by
      simp [tape,data,seedRows]
    rw [ext,eq]
    refine ⟨by rw [ih.1],?_,?_,?_⟩
    · rw [← ih.2.1]
      simp [erase,col]
    · have a := ih.2.2.1
      simp only [lens,seedRows,List.map_cons] at a ⊢
      rw [a];simp [weigh]
    · have a := ih.2.2.2
      simp only [marks,seedRows,weigh,List.map_cons] at a ⊢
      simp at a ⊢
      exact a

theorem rep_eq (g t : ℕ) : raw (List.replicate t g) = rep (g+1) (t+1) := by
  induction t with
  | zero => simp [rep,raw]
  | succ t ih =>
    rw [List.replicate_succ,raw,ih]
    unfold rep
    rw [geom_sum_succ (n:=t+1)]

theorem low_odd (gs : List ℕ) : Odd (raw gs) := by
  cases gs with
  | nil => exact ⟨0,rfl⟩
  | cons a ys => rw [raw,pow_succ',mul_assoc];exact ⟨_,rfl⟩

theorem exp_le (hn : Odd n) (e : 2^g*n=2^t*m) : t ≤ g := by
  by_contra! lt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  rw [pow_add,pow_succ, mul_assoc, mul_assoc] at e
  have a := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^g) e
  obtain ⟨y,hy⟩ := hn
  omega

theorem unique_raw : Function.Injective raw := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons a l =>
      have := (binary l).1
      have : 0 < 2^(a+1)*raw l := by positivity
      simp only [raw];omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have := (binary xs).1
      have : 0 < 2^(a+1)*raw xs := by positivity
      simp only [raw];omega
    | cons b ys =>
      simp only [raw,Nat.add_right_cancel_iff,List.cons.injEq]
      intro e
      have same : a=b := by
        have := exp_le (low_odd xs) e
        have := exp_le (low_odd ys) e.symm
        omega
      subst b
      exact ⟨rfl,ih (Nat.eq_of_mul_eq_mul_left (by positivity) e)⟩

def detects (n : ℕ) := ∃ g, n = raw [g,g] ∧ ¬ power g

theorem exact_odd {n : ℕ} (hit : detects n) : Odd n := by
  obtain ⟨_,rfl,_⟩ := hit
  exact low_odd _

theorem safe (hit : detects n) : ¬ n.Prime := by
  obtain ⟨l,rfl,bad⟩ := hit
  intro hp
  have eq : raw [l,l]=rep (l+1) 3 := rep_eq l 2
  rw [eq] at hp
  exact bad (necessary (Nat.succ_pos _) (by decide) hp).2

theorem exact_failed (g : ℕ) : detects (raw [g,g]) ↔ ¬ power g := by
  constructor
  · rintro ⟨a,s,h⟩
    obtain ⟨rfl,_⟩ := List.cons.inj (unique_raw s)
    exact h
  · exact fun h => ⟨g,rfl,h⟩

end BitRace.Replay.Composite.Ternary

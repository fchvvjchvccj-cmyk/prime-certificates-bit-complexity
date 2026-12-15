import RaceCoverReplay

/-! 若连续的候选指数相同，复用上次已知非零的差，且只将其乘入一次。 -/
namespace BitRace.PlusTrace.Cover
variable {R : Type} [CommRing R] [DecidableEq R]

structure Result (R : Type) where
  order : ℕ
  bag : R
  calls : ℕ

def fast (x : R) (k : ℕ) (last : Option ℕ) : List ℕ → Result R
  | [] => ⟨k,1,0⟩
  | q::l =>
    let d := k*l.prod
    if last=some d then fast x (k*q) last l
    else
      let z := EuclidStrip.binary x d-1
      if z=0 then
        let w := fast x k none l
        ⟨w.order,w.bag,w.calls+1⟩
      else
        let w := fast x (k*q) (some d) l
        ⟨w.order,z*w.bag,w.calls+1⟩

theorem calls (x : R) (k : ℕ) (last : Option ℕ) (l : List ℕ) :
    (fast x k last l).calls ≤ l.length := by
  induction l generalizing k last with
  | nil => simp [fast]
  | cons q l ih =>
    rw [fast,List.length_cons]
    dsimp only
    split
    · exact (ih _ _).trans (Nat.le_succ _)
    · split <;> exact Nat.succ_le_succ (ih _ _)

theorem same [Nontrivial R] (P : ℕ → Prop) (x : R) (k : ℕ) (last : Option ℕ) (l : List ℕ)
    (h : ∀ d, last=some d → IsUnit (EuclidStrip.binary x d-1)) :
    IsUnit (fast x k last l).bag ∧ P (fast x k last l).order ↔
    IsUnit (walk x k l).2 ∧ P (walk x k l).1 := by
  induction l generalizing k last with
  | nil => simp [fast,walk]
  | cons q l ih =>
    simp only [fast,walk]
    split
    next hh =>
      have hu := h _ hh
      rw [ite_eq_right hu.ne_zero]
      simp only [IsUnit.mul_iff,hu,true_and]
      exact ih _ _ h
    next hh =>
      split
      · exact ih _ _ (by simp)
      next hz =>
        simp only [IsUnit.mul_iff,and_assoc]
        apply and_congr_right
        intro hu
        apply ih
        intro d he
        cases he
        exact hu

def quick (n r : ℕ) (l : List ℕ) (a : ℕ) : Bool :=
  if h : 1<n then
    letI : NeZero n := ⟨by omega⟩
    let x := EuclidStrip.binary (a:ZMod n) r
    let w := fast x 1 none l
    decide (0<a ∧ a<n ∧ EuclidStrip.binary x l.prod=1 ∧ n<w.order^3 ∧
      w.bag.val.Coprime n ∧ rows w.order n=false)
  else false

theorem quick_eq (n r : ℕ) (l : List ℕ) (a : ℕ) : quick n r l a=check n r l a := by
  by_cases h : 1<n
  · let : NeZero n := ⟨by omega⟩
    let : Fact (1<n) := ⟨h⟩
    apply Bool.eq_iff_iff.mpr
    have ht := spec (l:=l) (a:=a) (r:=r) (by omega : 0<n)
    dsimp only at ht
    rw [ht,quick,dite_eq_left h]
    simp only [decide_eq_true_eq,EuclidStrip.binary_eq,← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val,h,true_and]
    have he := same (fun f => n<f^3 ∧ rows f n=false) ((a:ZMod n)^r) 1 none l (by simp)
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact and_left_comm.trans (he.trans and_left_comm)
  · rw [quick,dite_eq_right h]
    symm
    apply Bool.eq_false_iff.mpr
    intro ha
    by_cases hn : 0<n
    · exact h ((spec hn).mp ha).1
    · simp [check,hn] at ha

def run (n a : ℕ) :=
  if n.size<36 then EuclidStrip.decideAll n
  else if a=0 ∨ n≤a then false
  else
    let s := parts n
    quick n s.1 s.2 a

theorem run_eq (n a : ℕ) : run n a=choose n a := by simp only [run,choose,quick_eq]

end BitRace.PlusTrace.Cover

import BitRace.Replay.NormTwin
import BitRace.Replay.Core

/-! 低位在前读出 1、13、9，两个间隙必须等长。计数器在下一模块用 B 实现。 -/
namespace BitRace.NormOrbit.Twin

inductive Phase
  | start | one | two | three | up (i : Fin 18)
  | mid0 | mid1 | mid2 | down | high0 | high1 | high2 | done | bad
  deriving DecidableEq, Fintype

inductive Op
  | push | pop | keep

open Phase

def step : Phase → Bool → Phase × Op
  | start,true => (one,.keep)
  | one,false => (two,.keep)
  | two,false => (three,.keep)
  | three,false => (up 4,.keep)
  | up i,false => (up ⟨(i.val+1)%18,by omega⟩,.push)
  | up i,true => (if i.val=12 ∨ i.val=0 then mid0 else bad,.keep)
  | mid0,false => (mid1,.keep)
  | mid1,true => (mid2,.keep)
  | mid2,true => (down,.keep)
  | down,false => (down,.pop)
  | down,true => (high0,.keep)
  | high0,false => (high1,.keep)
  | high1,false => (high2,.keep)
  | high2,true => (done,.keep)
  | _,_ => (bad,.keep)

def act (k : ℕ) : Phase × Op → Phase × ℕ
  | (p,.keep) => (p,k)
  | (p,.push) => (p,k+1)
  | (p,.pop) => if k=0 then (bad,0) else (p,k-1)

def eval : Phase → ℕ → Bits → Bool
  | p,k,[] => decide (p=done ∧ k=0)
  | p,k,d::ds =>
    let q := act k (step p d)
    eval q.1 q.2 ds

theorem dead (k : ℕ) (w : Bits) : eval bad k w=false := by
  induction w with
  | nil => simp [eval]
  | cons d w ih => exact ih

theorem end_ok (k : ℕ) (w : Bits) : eval done k w=true ↔ k=0 ∧ w=[] := by
  cases w <;> simp [eval,step,act,dead]

def last : Bits := [true,false,false,true]

theorem high_ok (k : ℕ) (w : Bits) :
    eval high0 k w=true ↔ k=0 ∧ w=[false,false,true] := by
  iterate 3
    cases w
    · simp [eval]
    rename_i d w
    cases d <;> simp [eval,step,act,dead,end_ok]

theorem second_gap (k : ℕ) (w : Bits) :
    eval down k w=true ↔ w=List.replicate k false ++ last := by
  induction w generalizing k with
  | nil => cases k <;> simp [eval,last,List.replicate_succ]
  | cons d w ih =>
    cases d
    · cases k with
      | zero => simp [eval,step,act,dead,last]
      | succ k => simp [eval,step,act,ih,List.replicate_succ]
    · cases k <;> simp [eval,step,act,high_ok,last,List.replicate_succ]

def tail (k : ℕ) : Bits := [false,true,true] ++ (List.replicate k false ++ last)

theorem middle (k : ℕ) (w : Bits) : eval mid0 k w=true ↔ w=tail k := by
  unfold tail
  iterate 3
    cases w
    · simp [eval]
    rename_i d w
    cases d <;> simp [eval,step,act,dead,second_gap]

theorem first_gap (i : Fin 18) (k : ℕ) (w : Bits) :
    eval (up i) k w=true ↔ ∃ r, w=List.replicate r false ++ true::tail (k+r) ∧
      GoodGap (i.val+r) := by
  induction w generalizing i k with
  | nil =>
    constructor
    · simp [eval]
    · rintro ⟨_|r,h,_⟩ <;> simp [List.replicate_succ] at h
  | cons d w ih =>
    cases d
    · rw [eval,step,act]
      simp only [ih]
      constructor
      · rintro ⟨r,e,g⟩
        refine ⟨r+1,by simp [List.replicate_succ,e,show k+1+r=k+(r+1) by omega],?_⟩
        simp only [GoodGap,Nat.mod_add_mod] at g ⊢
        rwa [show i.val+(r+1)=i.val+1+r by omega]
      · rintro ⟨_|r,h,g⟩
        · simp at h
        simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at h
        refine ⟨r,by rw [show k+1+r=k+(r+1) by omega];exact h.2,?_⟩
        simp only [GoodGap,Nat.mod_add_mod]
        rwa [show i.val+1+r=i.val+(r+1) by omega]
    · simp only [eval,step,act]
      have e : GoodGap (i.val+0) ↔ i.val=12 ∨ i.val=0 := by
        simp [GoodGap,Nat.mod_eq_of_lt i.isLt]
      constructor
      · intro h
        split at h
        next g => exact ⟨0,by simp [(middle k w).mp h],e.mpr g⟩
        next => simp [dead] at h
      · rintro ⟨_|r,h,g⟩
        · rw [ite_eq_left (e.mp g),middle];simpa using h
        · simp [List.replicate_succ] at h

def word (r : ℕ) : Bits := [true,false,false,false] ++
  (List.replicate r false ++ true::tail r)

theorem parses (w : Bits) :
    eval start 0 w=true ↔ ∃ r, w=word r ∧ GoodGap (4+r) := by
  have expand : eval start 0 w=true ↔ ∃ v, w=[true,false,false,false]++v ∧ eval (up 4) 0 v=true := by
    iterate 4
      cases w
      · simp [eval]
      rename_i d w
      cases d <;> simp [eval,step,act,dead]
  rw [expand]
  simp only [first_gap,Nat.zero_add,show (4:Fin 18).val=4 by rfl]
  constructor
  · rintro ⟨_,rfl,r,rfl,g⟩;exact ⟨r,rfl,g⟩
  · rintro ⟨r,rfl,g⟩;exact ⟨_,rfl,r,rfl,g⟩

end BitRace.NormOrbit.Twin

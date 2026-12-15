import RaceFeedStream

/-! 首次去程修正 A 栈全部列。每轮读 B 栈一列时单独修正其当前块。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

abbrev Debt := Option Carry
def Fits (x n X : ℕ) : Debt → Prop
  | none => X=x
  | some c => X+2=x+n+c.val

variable {K N n x X : ℕ} (d : Codec K)

def changeDigit (x n : Digit K) : Debt → Debt × Digit K
  | none => (none,x)
  | some c =>
    let v := advance x n c
    (some v.1,v.2)

theorem digitStep {s : Debt} (h : Fits x n X s) :
    let v := changeDigit (digit K x) (digit K n) s
    v.2=digit K X ∧ Fits (x/2^K) (n/2^K) (X/2^K) v.1 := by
  cases s with
  | none =>
    change X=x at h
    subst X;exact ⟨rfl,rfl⟩
  | some c => exact Feed.step h

def correct (s : Debt) (c : Column3 K) : Debt × Column3 K :=
  let (x,n,z,h) := d.symm c
  let v := changeDigit x n s
  (v.1,d (v.2,n,z,h))

theorem plain (l : List (Column3 K)) : (pass (correct d) none l).2=l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h : correct d none c=(none,c) := by
      obtain ⟨⟨x,y,z,b⟩,rfl⟩ := d.surjective c
      simp [correct,changeDigit]
    simp only [pass,h,ih]

theorem fixed {s : Debt} (h : Fits x n X s) (N : ℕ) :
    (pass (correct d) s (ready d N x n)).2=ready d N X n := by
  induction N generalizing x n X s with
  | zero => rfl
  | succ N ih =>
    obtain ⟨e,r⟩ := digitStep (K:=K) h
    simp only [ready,pass,correct,Equiv.symm_apply_apply,e,ih r]

def layer (dir : Bool) : Rule (Debt × Mont.State K) (bits K) := fun s c =>
  let w := if dir then (s.1,c) else correct d s.1 c
  let v := step d dir s.2 w.2
  ((w.1,v.1),v.2)

theorem lifted (s : Debt) (q : Mont.State K) (l : List (Column3 K)) :
    both (layer d) (s,q) l =
    let z := pass (correct d) s l
    let v := both (step d) q z.2
    ((z.1,v.1),v.2) := by
  have f (b : Debt) (p : Mont.State K) (cs : List (Column3 K)) :
      walk (layer d false) (b,p) cs =
        let z := pass (correct d) b cs
        let v := walk (step d false) p z.2
        ((z.1,v.1),v.2) := by
    induction cs generalizing b p with
    | nil => rfl
    | cons c cs ih =>
      simp only [walk,pass,layer,Bool.false_eq_true,ite_false,ih]
  have r (b : Debt) (p : Mont.State K) (cs : List (Column3 K)) :
      walk (layer d true) (b,p) cs =
        let v := walk (step d true) p cs
        ((b,v.1),v.2) := by
    induction cs generalizing p with
    | nil => rfl
    | cons c cs ih => simp only [walk,layer,ite_true,ih]
  simp only [both,f,r]

end Stream
end BitRace.OrbitEnd.Feed

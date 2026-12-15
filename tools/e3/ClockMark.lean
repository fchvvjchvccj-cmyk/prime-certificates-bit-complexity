import tools.e3.ClockLaw
namespace BitRace.Replay.Composite.Clock
open Columns Finset

variable {w : ℕ} {Q : Type}

/-- 首位仅供计时使用，原表只能看到余下的载荷。 -/
def tag (b : Bool) (x : Row w) : Row (w+1) := ⟨b::x.val,by simp [x.property]⟩
def flag (x : Row (w+1)) := x.val.head?.getD false
def raw (x : Row (w+1)) : Row w := ⟨x.val.tail,by simp [x.property]⟩
def marks : List (Row (w+1)) → ℕ
  | [] => 0
  | x::xs => (flag x).toNat + marks xs

theorem init_marks (xs : List (Row w)) : marks (xs.map (tag true)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [marks,flag,tag,ih,add_comm]

abbrev Digit := Fin 288
abbrev Meter (Q : Type) := Q × Digit × Bool × Bool
def counted (f : Rule Q w) : Rule (Meter Q) (w+1) := fun ⟨q,j,take,seen⟩ x =>
  let y := f q (raw x)
  let keep := flag x && !take
  ((y.1,j,take && !flag x,seen || keep),tag keep y.2)

theorem scan (f : Rule Q w) (xs : List (Row (w+1))) (q : Q) (j : Digit) (take seen : Bool) :
    ∃ (ys : List (Row (w+1))) (u v : Bool),
    walk (counted f) (q,j,take,seen) xs = (((walk f q (xs.map raw)).1,j,u,v),ys) ∧
    ys.map raw = (walk f q (xs.map raw)).2 ∧
    marks ys = marks xs - take.toNat ∧ (v = true ↔ seen = true ∨ 0 < marks ys) ∧
    (u = true ↔ take = true ∧ marks xs = 0) := by
  induction xs generalizing q take seen with
  | nil => exact ⟨[],take,seen,rfl,rfl,by simp [marks],by simp [marks],by simp [marks]⟩
  | cons x xs ih =>
    let z := f q (raw x)
    let keep := flag x && !take
    obtain ⟨ys,u,v,h,r,a,b,c⟩ := ih z.1 (take && !flag x) (seen || keep)
    refine ⟨tag keep z.2::ys,u,v,?_,?_,?_,?_,?_⟩
    · simp only [walk,List.map_cons,counted]
      unfold z keep at *
      rw [h]
    · simp only [List.map_cons,r,walk]
      rfl
    · rw [marks,marks,a,show flag (tag keep z.2) = keep from rfl]
      unfold keep
      cases take <;> cases flag x <;> simp
    · rw [marks,show flag (tag keep z.2) = keep from rfl,b]
      cases seen <;> cases keep <;> simp
    · rw [c,marks];cases take <;> cases flag x <;> simp

def before (q : Q) (g j : Digit) : Meter Q :=
  (q, if j.val=0 then g else ⟨j.val-1,by omega⟩, decide (j.val=0),false)

theorem spend (f : Rule Q w) (xs : List (Row (w+1))) (q : Q) (g j : Digit)
    (k : ℕ) (eq : j.val + (g.val+1)*marks xs = k+1) :
    ∃ (ys : List (Row (w+1))) (i : Digit) (v : Bool),
    walk (counted f) (before q g j) xs = (((walk f q (xs.map raw)).1,i,false,v),ys) ∧
    ys.map raw = (walk f q (xs.map raw)).2 ∧
    i.val + (g.val+1)*marks ys = k ∧ ((i.val=0 ∧ v=false) ↔ k=0) := by
  let i : Digit := if j.val=0 then g else ⟨j.val-1,by omega⟩
  obtain ⟨ys,u,v,h,r,a,b,c⟩ := scan f xs q i (decide (j.val=0)) false
  have e : i.val + (g.val+1)*marks ys = k := by
    rw [a]
    unfold i
    by_cases hz : j.val=0
    · have pos : 0 < marks xs := by
        by_contra! bad
        rw [show marks xs = 0 by omega,mul_zero] at eq
        omega
      simp only [hz,ite_true,decide_true,Bool.toNat_true]
      have l := congrArg ((g.val+1)*·) (Nat.sub_add_cancel (show 1 ≤ marks xs from pos))
      rw [mul_add,mul_one] at l
      omega
    · simp only [hz,ite_false,decide_false,Bool.toNat_false,Nat.sub_zero]
      omega
  have no : u=false := by
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨d,l⟩ := c.mp t
    rw [l,mul_zero] at eq
    simp at d
    omega
  subst u
  refine ⟨ys,i,v,h,r,e,?_⟩
  rw [← e,Nat.add_eq_zero_iff,Nat.mul_eq_zero]
  cases v <;> simp at b ⊢ <;> omega

end BitRace.Replay.Composite.Clock

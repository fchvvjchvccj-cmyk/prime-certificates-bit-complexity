import BitRace.Replay.StretchIngress

namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel Slide
variable {I : Type} {K J n x m : ℕ}

theorem egress (A : Adapter I K (5*K+1) m) (e : Wire K)
    (saved : x<2^K) (a : Duo) (J n p : ℕ) (q : Bool) :
    (flow (Book.finish A e) (low K x,q) (bed e J a n p)).2=Trim.frame A.raw J n x := by
  induction J generalizing x n p q a with
  | zero => rfl
  | succ J ih =>
    let d := lowPair ((2:ℤ)^K) a
    let flag := q && decide ((signed K d.y).val=0)
    have h : (Book.finish A e).step (low K x,q) (e (label K d (stamp K n p))) =
        ((low K 0,flag),some (A.raw.write (low K n) (low K x))) := by
      simp only [Book.finish,Equiv.symm_apply_apply,label,stamp]
      rfl
    rw [bed,digits,deck,flow,h,Trim.frame,Nat.div_eq_of_lt saved]
    exact congrArg (List.cons _) (ih (x:=0) (by positivity) (highPair (2^K) a)
      (n/2^K) (p/2) flag)

theorem fits (small : x<n) (room : 3*n ≤ (2^K)^J) :
    padded (2^K) J (original first x n) := by
  have r : 3*(n:ℤ) ≤ ((2:ℤ)^K)^J := by exact_mod_cast room
  simp [padded,height,original,first,unsigned]
  omega

theorem canPivot (x : ℕ) (ho : Odd n) : odd (original first x n) := by
  right
  have h := Nat.odd_iff.mp ho
  simp [original,first,unsigned]
  exact_mod_cast h

theorem landed (x n : ℕ) : content (original first x n)=Nat.gcd n x := by
  simp [content,original,first,unsigned,Int.gcd,Nat.gcd_comm x n]

def splitFlag (x n : ℕ) := decide (0<x ∧ 1<Nat.gcd n x)

theorem splitFlag_eq (x n : ℕ) : (!(decide (x=0)) && !(decide (content (original first x n)≤1))) =
    splitFlag x n := by
  apply Bool.eq_iff_iff.mpr
  rw [landed,splitFlag]
  simp

end BitRace.PowerClass.Stretch.Sparse.Descend

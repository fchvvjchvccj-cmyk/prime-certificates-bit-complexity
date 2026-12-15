import BitRace.ProjectiveRace

/-! Logical all-ones track. The compressed state table reads
and writes exactly three physical K-bit tracks and one marker. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
open Shift.Cyclic
variable {K N x y t m n : ℕ}

def dropX (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (v : Column (MulDigit.width K)) : Column (span K) :=
  let (_,y,n,t,m) := e.symm v
  s (t,y,n,m)

def addX (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (v : Column (span K)) : Column (MulDigit.width K) :=
  let (t,y,n,m) := s.symm v
  e (MulDigit.digit K (2^K-1),y,n,t,m)

theorem reduced (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (N x y n t m : ℕ) :
    (rows e N x y n t m).map (dropX e s) = strip s N t y n m := by
  induction N generalizing x y n t m with
  | zero => rfl
  | succ N ih => simp only [rows,List.map_cons,dropX,Equiv.symm_apply_apply,lane,strip,cell,ih]

theorem mask (hp : 0 < x) (N : ℕ) :
    (x^(N+1)-1)%x = x-1 ∧ (x^(N+1)-1)/x=x^N-1 := by
  have h : x^(N+1)-1=(x-1)+x*(x^N-1) := by
    rw [pow_succ',Nat.mul_sub_left_distrib,Nat.mul_one]
    have le := Nat.le_self_pow (show N+1 ≠ 0 by omega) x
    rw [pow_succ'] at le
    omega
  have small : x-1<x := by omega
  rw [h,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
    Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,zero_add]
  exact ⟨rfl,rfl⟩

theorem expanded (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (N y n t m : ℕ) :
    (strip s N t y n m).map (addX e s) = rows e N ((2^K)^N-1) y n t m := by
  induction N generalizing y n t m with
  | zero => rfl
  | succ N ih =>
    rw [strip,List.map_cons,ih,rows,(mask (by positivity : 0 < 2^K) N).2]
    have same : MulDigit.digit K ((2^K)^(N+1)-1) = MulDigit.digit K (2^K-1) := by
      apply Fin.ext
      change _ % 2^K = _ % 2^K
      rw [(mask (by positivity : 0 < 2^K) N).1,Nat.mod_eq_of_lt
        (show 2^K-1<2^K by have := pow_pos (by decide : 0 < (2:ℕ)) K;omega)]
    simp only [addX,Equiv.symm_apply_apply,cell,lane,same]

def shrink {Q : Type} {u v : ℕ} (r : Rule Q u)
    (ins : Column v → Column u) (out : Column u → Column v) : Rule Q v :=
  fun q c => let a := r q (ins c);(a.1,out a.2)

theorem zipped {Q : Type} {u v : ℕ} (r : Rule Q u)
    (ins : Column v → Column u) (out : Column u → Column v) (q : Q)
    (cs : List (Column v)) :
    walk (shrink r ins out) q cs =
      let z := walk r q (cs.map ins)
      (z.1,z.2.map out) := by
  induction cs generalizing q with
  | nil => rfl
  | cons a l ih => simp only [walk,List.map_cons,shrink,ih]

def liftBack {u v : ℕ} (f : Column u → Column v) : Column u → Column v :=
  fun c => revCol (f (revCol c))

theorem flipped {u v : ℕ} (f : Column u → Column v) (cs : List (Column u)) :
    (flip cs).map (liftBack f) = flip (cs.map f) := by
  simp [Sweep.flip,List.map_reverse,liftBack,Function.comp_def,Mont.rev_rev]

end BitRace.PowerClass.Degree.Projective.Cancel

namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit
open Shift.Cyclic
variable {K N x y t m n : ℕ}

def rule (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K)) :
    Bool → Rule (Mont.State K) (span K)
  | false => shrink (Mont.forward e) (addX e s) (dropX e s)
  | true => shrink (Mont.reverse e) (liftBack (addX e s)) (liftBack (dropX e s))

theorem dual (e : Lane K ≃ Column (MulDigit.width K)) (s : Cell K ≃ Column (span K))
    (ys : y < (2^K)^N) (ns : n < (2^K)^N) (ts : t < (2^K)^N) (ms : m < 2^N) :
    let X := (2^K)^N-1
    let z := both (rule e s) (Mont.initial K) (strip s N t y n m)
    let r := both (Mont.rule e) (Mont.initial K) (rows e N X y n t m)
    z.1=r.1 ∧ z.2=r.2.map (dropX e s) := by
  let X := (2^K)^N-1
  let cs := rows e N X y n t m
  let p := walk (Mont.forward e) (Mont.initial K) cs
  obtain ⟨hp,_,_,_⟩ := Mont.pass e (Mont.head K X y n t m) ys ns ts ms
  have car : (p.2.map (dropX e s)).map (addX e s) = p.2 := by
    have full : p.2 = rows e N X y n
        ((Mont.initial K).carry.val+t+(MulDigit.digit K X).val*y+(Mont.low K n (t+X%2^K*y)).val*n)
        ((Mont.initial K).mark.toNat+2*m) := hp
    rw [full,reduced,expanded]
  have route : (Sweep.flip (p.2.map (dropX e s))).map (liftBack (addX e s)) =
      Sweep.flip p.2 := by rw [flipped,car]
  simp only [both,rule,Mont.rule,Bool.false_eq_true,ite_false,ite_true,zipped,expanded]
  unfold p cs X at route
  rw [route]
  refine ⟨rfl,?_⟩
  simp [Sweep.flip,List.map_reverse,liftBack,Function.comp_def,Mont.rev_rev]

end BitRace.PowerClass.Degree.Projective.Cancel

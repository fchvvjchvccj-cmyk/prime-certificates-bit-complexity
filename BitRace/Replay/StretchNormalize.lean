import BitRace.Replay.StretchSpindle

/-! Canonical reduction following a product, a fused multiply-add,
or an addition. The first sweep compares against n and 2n without
performing signed arithmetic. The second uses the selected offset
and restores the moving selector. Every accumulator is finite. -/
namespace BitRace.PowerClass.Stretch.Sparse.Offset
open Wheel

inductive Op where
  | product
  | fused
  | mix
  deriving DecidableEq

instance : Fintype Op where
  elems := {.product,.fused,.mix}
  complete d := by cases d <;> simp

def term : Op → ℕ → ℕ → ℕ → ℕ
  | .product, _, _, t => t
  | .fused, _, y, t => y+t
  | .mix, x, y, _ => x+y

def bindX : Op → ℕ → ℕ → ℕ
  | .product, _, a => a
  | .fused, x, _ => x
  | .mix, x, _ => x

def bindY : Op → ℕ → ℕ → ℕ
  | .product, y, _ => y
  | .fused, _, a => a
  | .mix, _, a => a

def total (op : Op) (x y t n R q c : ℕ) :=
  c+term op x y t+q*(R-1-n)

def acc (op : Op) (K x y t n q c : ℕ) :=
  total op (x%2^K) (y%2^K) (t%2^K) (n%2^K) (2^K) q c

variable {K J x y z t n S R b : ℕ}

theorem inverted (pos : 0<b) (fit : n < b*R) :
    b*R-1-n = b-1-n%b + b*(R-1-n/b) := by
  have top := (Nat.div_lt_iff_lt_mul pos).mpr
    (show n<R*b from fit.trans_eq (Nat.mul_comm b R))
  have small := Nat.mod_lt n pos
  have eq := Nat.mod_add_div n b
  have high := congrArg (b*·) (show R=(R-1-n/b)+(n/b+1) by omega)
  rw [Nat.mul_add,Nat.mul_succ] at high
  omega

theorem split (op : Op) (K x y t q c : ℕ) (fit : n<(2^K)^(J+1)) :
    let v := total op x y t n ((2^K)^(J+1)) q c
    let w := acc op K x y t n q c
    low K w=low K v ∧
      total op (x/2^K) (y/2^K) (t/2^K) (n/2^K) ((2^K)^J) q (w/2^K) = v/2^K := by
  let B := 2^K
  have pos : 0<B := by unfold B;positivity
  have sub := inverted (n:=n) pos (R:=B^J) (by unfold B;rwa [← pow_succ'])
  have digits : term op x y t = term op (x%B) (y%B) (t%B)+B*term op (x/B) (y/B) (t/B) := by
    cases op <;> simp only [term] <;>
      linarith only [Nat.mod_add_div x B,Nat.mod_add_div y B,Nat.mod_add_div t B]
  have eq : total op x y t n (B^(J+1)) q c =
      acc op K x y t n q c+B*(term op (x/B) (y/B) (t/B)+q*(B^J-1-n/B)) := by
    rw [total,pow_succ',sub,digits,acc,total]
    unfold B
    ring
  dsimp only
  rw [eq]
  refine ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm,?_⟩
  rw [Nat.add_mul_div_left _ _ pos]
  exact Nat.add_assoc _ _ _

theorem carry (op : Op) (K x y t n : ℕ) (q : Fin 3) (c : Fin 4) :
    acc op K x y t n q.val c.val / 2^K < 4 := by
  have pos : 0<2^K := by positivity
  have dx := Nat.mod_lt x pos
  have dy := Nat.mod_lt y pos
  have dt := Nat.mod_lt t pos
  have bound := Nat.mul_le_mul (show q.val ≤ 2 by omega)
    (show 2^K-1-n%2^K ≤ 2^K-1 by omega)
  rw [Nat.div_lt_iff_lt_mul pos,acc,total]
  cases op <;> simp only [term] <;> omega

abbrev Carry := Fin 3 → Fin 4
def init : Carry := fun i => ⟨i.val,by omega⟩
def pick (k : Carry) : Fin 3 :=
  if 2≤(k 2).val then 2 else if 1≤(k 1).val then 1 else 0

theorem seed (op : Op) (q : Fin 3) (x y t : ℕ) (fit : n<R) :
    total op x y t n R q.val (init q).val = term op x y t + q.val*(R-n) := by
  rw [total,show R-n=1+(R-1-n) by omega,Nat.mul_add,Nat.mul_one]
  simp only [init]
  omega

theorem select (d : Carry) (pos : 0<n) (room : 3*n ≤ R) (fit : S<3*n)
    (eq : ∀ i : Fin 3, (d i).val = (S+i.val*(R-n))/R) :
    S+(pick d).val*(R-n)=(pick d).val*R + S%n := by
  have p : 0<R := (Nat.mul_pos (by decide : 0<3) pos).trans_le room
  have h2 : (d 2).val = (S+2*(R-n))/R := eq 2
  have h1 : (d 1).val = (S+1*(R-n))/R := eq 1
  have test2 : 2≤(d 2).val ↔ 2*n≤S := by
    rw [h2,Nat.le_div_iff_mul_le p]
    omega
  have test1 : 1≤(d 1).val ↔ n≤S := by
    rw [h1,Nat.le_div_iff_mul_le p]
    omega
  by_cases big : 2*n≤S
  · have m : S%n=S-2*n := by
      conv => lhs; rw [show S=S-2*n+2*n by omega]
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : S-2*n<n)]
    rw [pick,ite_eq_left (test2.mpr big),m]
    change S+2*(R-n)=2*R+(S-2*n)
    omega
  rw [pick,ite_eq_right (mt test2.mp big)]
  by_cases large : n≤S
  · have m : S%n=S-n := by
      conv => lhs; rw [show S=S-n+n by omega]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : S-n<n)]
    rw [ite_eq_left (test1.mpr large),m]
    change S+1*(R-n)=1*R+(S-n)
    omega
  rw [ite_eq_right (mt test1.mp large),Nat.mod_eq_of_lt (by omega : S<n)]
  simp

end BitRace.PowerClass.Stretch.Sparse.Offset

namespace BitRace.PowerClass.Stretch.Sparse.Offset
open Wheel
variable {K J x y z t n m : ℕ}

theorem low_lane (K x q J : ℕ) :
    low K (x+q*(2^K)^(J+1))=low K x := by
  apply Fin.ext
  rw [low,low,pow_succ,← Nat.mul_assoc]
  exact Nat.add_mul_mod_self_right _ _ _

theorem div_lane (K x q J : ℕ) :
    (x+q*(2^K)^(J+1))/2^K=x/2^K+q*(2^K)^J := by
  rw [pow_succ,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (by positivity)]

theorem same (e : Wire K) (J x y z n t m i j : ℕ) :
    rows e J (x+i*(2^K)^J) (y+j*(2^K)^J) z n t m =
      rows e J x y z n t m := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih =>
    rw [rows,rows,div_lane,div_lane,ih,col,col,low_lane,low_lane]

end BitRace.PowerClass.Stretch.Sparse.Offset

namespace BitRace.PowerClass.Stretch.Sparse.Offset
open Wheel

abbrev State := Carry × Bool
abbrev Mode := Option (Fin 3)
def origin : State := (init,true)

variable {K J x y z t n m : ℕ}

def advance (op : Op) (v : State) (c : Lane K) : State :=
  let (x,y,_,n,t,_) := c
  (fun i => ⟨acc op K x.val y.val t.val n.val i.val (v.1 i).val / 2^K,
    carry op K _ _ _ _ i (v.1 i)⟩,false)

def updateRow (op : Op) (mode : Mode) (v : State) (c : Lane K) : Lane K :=
  match mode with
  | none => c
  | some i =>
    let (x,y,z,n,t,_) := c
    let r := acc op K x.val y.val t.val n.val i.val (v.1 i).val
    (low K (bindX op x.val r),low K (bindY op y.val r),z,n,0,v.2)

def task (e : Wire K) (op : Op) (mode : Mode) : Slide.Rule State (5*K+1) where
  step v c :=
    let w := e.symm c
    (advance op v w,some (e (updateRow op mode v w)))
  final _ := none

def values (op : Op) (J K x y n t : ℕ) (v : State) (i : Fin 3) :=
  total op x y t n ((2^K)^J) i.val (v.1 i).val

def deliver (e : Wire K) (op : Op) (J x y z n t m : ℕ) (v : State) : Mode →
    List (Column (5*K+1))
  | none => rows e J x y z n t m
  | some i =>
    let s := values op J K x y n t v i
    rows e J (bindX op x s) (bindY op y s) z n 0 v.2.toNat

theorem project (op : Op) (v : State) (i : Fin 3) (x y z t n m K : ℕ) :
    ((advance op v (col K x y z n t m)).1 i).val =
      acc op K x y t n i.val (v.1 i).val / 2^K := by
  simp only [advance,col,low,acc,Nat.mod_mod]

theorem down (op : Op) (v : State) (x y z t m : ℕ) (i : Fin 3)
    (fit : n<(2^K)^(J+1)) :
    values op J K (x/2^K) (y/2^K) (n/2^K) (t/2^K) (advance op v (col K x y z n t m)) i =
      values op (J+1) K x y n t v i / 2^K := by
  rw [values,project]
  exact (split op _ _ _ _ _ _ fit).2

theorem output (op : Op) (v : State) (i : Fin 3) (x y z t m : ℕ)
    (fit : n<(2^K)^(J+1)) :
    let s := values op (J+1) K x y n t v i
    updateRow op (some i) v (col K x y z n t m) =
      col K (bindX op x s) (bindY op y s) z n 0 v.2.toNat := by
  let a := acc op K x y t n i.val (v.1 i).val
  have h : low K a = low K (values op (J+1) K x y n t v i) :=
    (split op _ _ _ _ _ _ fit).1
  have eq : acc op K (x%2^K) (y%2^K) (t%2^K) (n%2^K) i.val (v.1 i).val = a := by
    simp only [a,acc,Nat.mod_mod]
  have keep (r : ℕ) : low K ((low K r).val) = low K r := Fin.ext (Nat.mod_mod _ _)
  have mark : bit v.2.toNat = v.2 := by cases v.2 <;> rfl
  have zero : low K 0=0 := by apply Fin.ext;exact Nat.zero_mod _
  dsimp only
  simp only [updateRow,col,mark,zero,show acc op K (low K x).val (low K y).val
      (low K t).val (low K n).val i.val (v.1 i).val=a from eq]
  cases op <;> simp only [bindX,bindY,keep,h]

theorem delivered (e : Wire K) (op : Op) (v : State) (mode : Mode)
    (x y z t m : ℕ) (fit : n<(2^K)^(J+1)) :
    deliver e op (J+1) x y z n t m v mode =
      e (updateRow op mode v (col K x y z n t m)) ::
      deliver e op J (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2)
        (advance op v (col K x y z n t m)) mode := by
  cases mode with
  | none => rfl
  | some i =>
    rw [deliver,deliver,output op v i x y z t m fit]
    rw [rows,down op v x y z t m i fit]
    have half : v.2.toNat/2=0 := Nat.div_eq_of_lt (Bool.toNat_lt _)
    rw [Nat.zero_div,half]
    cases op <;> rfl

theorem law (e : Wire K) (op : Op) (mode : Mode) (v : State)
    (fit : n < (2^K)^J) (sx : x < (2^K)^J) (sy : y < (2^K)^J)
    (st : t < (2^K)^J) (z m : ℕ) :
    let r := Slide.flow (task e op mode) v (rows e J x y z n t m)
    r.2=deliver e op J x y z n t m v mode ∧
      ∀ i, (r.1.1 i).val = values op J K x y n t v i/(2^K)^J := by
  induction J generalizing x y z n t m v with
  | zero =>
    simp only [pow_zero] at fit sx sy st
    refine ⟨by cases mode <;> rfl,?_⟩
    intro i
    cases op <;> simp [Slide.flow,rows,values,total,term,show x=0 by omega,show y=0 by omega,
      show t=0 by omega]
  | succ J ih =>
    let c := col K x y z n t m
    have move : (task e op mode).step v (e c) =
        (advance op v c,some (e (updateRow op mode v c))) := by simp [task]
    obtain ⟨tail,clock⟩ := ih (advance op v c) (divide_tail (by positivity) fit)
      (divide_tail (by positivity) sx) (divide_tail (by positivity) sy)
      (divide_tail (by positivity) st) (z/2^K) (m/2)
    dsimp only
    rw [rows,Slide.flow,move]
    refine ⟨?_,?_⟩
    · rw [delivered e op v mode x y z t m fit]
      change (e (updateRow op mode v c) :: (Slide.flow (task e op mode) (advance op v c) _).2)=_
      rw [tail]
    · intro i
      have f := clock i
      rw [show values op J K _ _ _ _ (advance op v c) i = _ from down op v x y z t m i fit,
        Nat.div_div_eq_div_mul,← pow_succ'] at f
      exact f

end BitRace.PowerClass.Stretch.Sparse.Offset

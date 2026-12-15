import RaceFeedCarry

/-! 合并三轨的列顺序为首值、模数、次值、标志。第一列标记由控制器注入。
    后两种入口共用此列处理。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

open LucasSweep (Codec)

abbrev Column3 (K : ℕ) := Column (LucasSweep.bits K)
abbrev State := Mode × Bool

variable {K N n x y X Y : ℕ} (e : Full K) (d : Codec K)

def packed : ℕ → ℕ → ℕ → ℕ → List (Column3 K)
  | 0,_,_,_ => []
  | j+1,x,y,n => d (digit K x,digit K n,digit K y,false) ::
      packed j (x/2^K) (y/2^K) (n/2^K)

theorem length (N x y n : ℕ) : (packed d N x y n).length=N := by
  induction N generalizing x y n with
  | zero => rfl
  | succ j ih => simp [packed,ih]

def make (s : State) (x y n : Digit K) : State × Hardware.Col K :=
  let v := adjust x y n s.1
  ((v.1,false),e (v.2.1,v.2.2,n,0,s.2))

def read : Pre State (LucasSweep.bits K) K := fun s c =>
  let (x,n,y,_) := d.symm c
  make e s x y n

theorem encode {s : Mode} (rel : Rel x y n X Y s) (N : ℕ) (m : ℕ) (hm : m≤1) :
    (pass (read e d) (s,decide (m%2=1)) (packed d N x y n)).2=rows e N X Y n 0 m := by
  induction N generalizing x y n X Y s m with
  | zero => rfl
  | succ j ih =>
    obtain ⟨hx,hy,hr⟩ := shift (K:=K) rel
    have t := ih hr 0 (by decide)
    simp only [packed,pass,rows,read,Equiv.symm_apply_apply,make,hx,hy,lane,
      show m/2=0 by omega,Nat.zero_div]
    exact congrArg (List.cons _) t

theorem layout {s : Mode} (rel : Rel x y n X Y s) (N : ℕ) :
    (pass (read e d) (s,true) (packed d N x y n)).2=rows e N X Y n 0 1 :=
  encode e d rel N 1 le_rfl

def raw : Mode := some (0,0)

theorem rawRel (hn : 2≤n) (x y : ℕ) : Rel x y n (x+n-2) (y+n-2) raw := by
  change _+2=x+n+0 ∧ _+2=y+n+0
  omega

end BitRace.OrbitEnd.Feed

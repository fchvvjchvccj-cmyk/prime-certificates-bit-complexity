import BitRace.Replay.StretchPairedReadSigns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
Column-parallel quotient selection for unscaled Horner multiplication.
Fixed B = 2^K. Every round tests all 2*B possible quotient digits in
a single sweep using a finite vector of (4*B)^(2*B) possible carries.
The width of this control table is not the bit cost or a small hardware
claim. No multiplier, dividend, or modulus is passed to the finite
lookup as a global integer. Only the active single digits are inspected.
The complement decomposition is shared mathematically with the EF18
Offset proof (R0006); no heavy reciprocal or polynomial import.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Horner

open Finset

variable {K J n x t R : ℕ}

abbrev Guess (K : ℕ) := Fin (2*2^K)
abbrev Carry (K : ℕ) := Fin (4*2^K)
abbrev Table (K : ℕ) := Guess K → Carry K

theorem size (K : ℕ) : Fintype.card (Table K)=(4*2^K)^(2*2^K) := by
  change Fintype.card (Fin (2*2^K) → Fin (4*2^K)) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def initial (K : ℕ) : Table K := fun r => ⟨r.val,by have := r.isLt;omega⟩

def mass (a x n l : Block K) (q : Table K) (r : Guess K) :=
  (q r).val + l.val + a.val*x.val + r.val*(2^K-1-n.val)

theorem bounded {b c l a x r y : ℕ} (hc : c<4*b) (hl : l<b)
    (ha : a<b) (hx : x<b) (hr : r<2*b) (hy : y<b) :
    (c+l+a*x+r*y)/b < 4*b := by
  have av : a*x+b ≤ b*b := by
    calc
      _ ≤ b*x+b := Nat.add_le_add_right (Nat.mul_le_mul_right _ ha.le) _
      _ = b*(x+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  have rv : r*y+2*b ≤ 2*b*b := by
    calc
      _ ≤ 2*b*y+2*b := Nat.add_le_add_right (Nat.mul_le_mul_right _ hr.le) _
      _ = 2*b*(y+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hy
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_assoc 4]
  rw [Nat.mul_assoc 2] at rv
  by_cases h : 2≤b
  · have := Nat.mul_le_mul_right b h
    omega
  have : b=1 := by omega
  subst b
  omega

def shift (a x n l : Block K) (q : Table K) : Table K := fun r =>
  ⟨mass a x n l q r/2^K,
    bounded (q r).isLt l.isLt a.isLt x.isLt r.isLt
      (by have := Nat.two_pow_pos K; omega)⟩

def total (J : ℕ) (a : Block K) (x n t : ℕ) (l : Block K) (q : Table K) (r : Guess K) :=
  (q r).val + l.val + 2^K*t + a.val*x + r.val*((2^K)^J-1-n)

def amount (a : Block K) (x t : ℕ) := 2^K*t+a.val*x

theorem complement {b : ℕ} (pos : 0<b) (fit : n<b*R) :
    b*R-1-n = b-1-n%b + b*(R-1-n/b) := by
  have top := (Nat.div_lt_iff_lt_mul pos).mpr (show n<R*b from fit.trans_eq (Nat.mul_comm b R))
  have small := Nat.mod_lt n pos
  have eq := Nat.mod_add_div n b
  have high := congrArg (b*·) (show R=(R-1-n/b)+(n/b+1) by omega)
  rw [Nat.mul_add,Nat.mul_succ] at high
  omega

theorem decompose (a : Block K) (x t : ℕ) (l : Block K) (q : Table K)
    (r : Guess K) (fit : n<(2^K)^(J+1)) :
    total (J+1) a x n t l q r =
    (low K (mass a (low K x) (low K n) l q r)).val +
    2^K*total J a (x/2^K) (n/2^K) (t/2^K) (low K t)
      (shift a (low K x) (low K n) l q) r := by
  let b := 2^K
  let v := mass a (low K x) (low K n) l q r
  have digit : (low K v).val+b*(shift a (low K x) (low K n) l q r).val=v :=
    Nat.mod_add_div v b
  have ax : a.val*((low K x).val+b*(x/b))=a.val*x :=
    congrArg (a.val*·) (Nat.mod_add_div x b)
  have bt : b*((low K t).val+b*(t/b))=b*t :=
    congrArg (b*·) (Nat.mod_add_div t b)
  have sub := congrArg (r.val*·) (complement (n:=n) (R:=b^J)
    (by positivity : 0<b) (by unfold b;rwa [← pow_succ']))
  rw [total,total,pow_succ' (2^K)]
  change (low K (mass a (low K x) (low K n) l q r)).val+
    b*(shift a (low K x) (low K n) l q r).val=
    (q r).val+l.val+a.val*(low K x).val+r.val*(b-1-n%b) at digit
  unfold b at sub ax bt digit
  linarith only [sub,ax,bt,digit]

theorem parts (a : Block K) (x t : ℕ) (l : Block K) (q : Table K)
    (r : Guess K) (fit : n<(2^K)^(J+1)) :
    let v := mass a (low K x) (low K n) l q r
    let next := shift a (low K x) (low K n) l q
    let S := total (J+1) a x n t l q r
    low K S = low K v ∧
      S/2^K=total J a (x/2^K) (n/2^K) (t/2^K) (low K t) next r := by
  dsimp only
  rw [decompose a x t l q r fit]
  have h := Nat.two_pow_pos K
  constructor
  · apply Fin.ext
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (low K _).isLt)
  rw [Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt (low K _).isLt,Nat.zero_add]

theorem launch (a : Block K) (x t : ℕ) (r : Guess K) (fit : n<(2^K)^J) :
    total J a x n t 0 (initial K) r = amount a x t + r.val*((2^K)^J-n) := by
  rw [total,amount,show (2^K)^J-n=1+((2^K)^J-1-n) by omega,Nat.mul_add,Nat.mul_one]
  simp only [initial,Fin.val_zero]
  omega

theorem shut (a : Block K) (l : Block K) (q : Table K) (r : Guess K) :
    total 0 a 0 0 0 l q r=(q r).val+l.val := by simp [total]

def overflow (q : Table K) (l : Block K) (r : Guess K) := (q r).val+l.val

def legal (q : Table K) (l : Block K) : Finset (Guess K) :=
  univ.filter fun r => r.val≤overflow q l r

theorem hasZero (q : Table K) (l : Block K) : (legal q l).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_univ _,Nat.zero_le _⟩⟩

def pick (q : Table K) (l : Block K) := (legal q l).max' (hasZero q l)

theorem small (a : Block K) (hx : x<n) (ht : t<n) :
    amount a x t/n < 2*2^K := by
  have ab := Nat.mul_le_mul_right x a.isLt.le
  have xx := Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos K)
  have tt := Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos K)
  rw [Nat.div_lt_iff_lt_mul (by omega),amount,Nat.mul_assoc 2]
  omega

theorem selected (a : Block K) (hx : x<n) (ht : t<n) (bound : n≤R)
    (q : Table K) (l : Block K)
    (h : ∀ r : Guess K, overflow q l r = (amount a x t+r.val*(R-n))/R) :
    (pick q l).val=amount a x t/n := by
  have pos : 0<n := by omega
  have test (r : Guess K) : r ∈ legal q l ↔ r.val≤amount a x t/n := by
    have eq := congrArg (r.val*·) (Nat.sub_add_cancel bound)
    rw [Nat.mul_add] at eq
    rw [legal,mem_filter,and_iff_right (mem_univ _),h r,
      Nat.le_div_iff_mul_le (pos.trans_le bound),Nat.le_div_iff_mul_le pos]
    omega
  let top : Guess K := ⟨amount a x t/n,small a hx ht⟩
  have good : top ∈ legal q l := (test top).mpr le_rfl
  exact le_antisymm ((test (pick q l)).mp (max'_mem (legal q l) (hasZero q l)))
    (show top ≤ pick q l from le_max' (legal q l) top good)

theorem remainder {s r : ℕ} (pos : 0<n) (hr : r=s/n) (fit : n<R) :
    (s+r*(R-n))%R=s%n := by
  have h := congrArg (r*·) (Nat.sub_add_cancel fit.le)
  rw [Nat.mul_add] at h
  have eq : s%n+r*n=s := by rw [hr,Nat.mul_comm _ n,Nat.mod_add_div]
  rw [show s+r*(R-n)=s%n+r*R by omega,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ((Nat.mod_lt s pos).trans fit)]

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Horner

import RaceDuoRoots

/-! 两个投影共用一张指数网格。每个方向用首一余数树核对全部差值，
    最后只检验一个乘积是否为单位。 -/
namespace BitRace.PlusTrace.Duo
open Batch
variable {R : Type} [CommRing R]

def height (b : ℕ) := (b+3)/6
def side (e : ℕ) := 2^e
def giant (e j : ℕ) := side e*(j+1)

def packet (f : ℕ → R) (e : ℕ) :=
  sweep (points (fun j => f (giant e j)) 0 e) (full (modulus (points f 0 e)))

theorem inner (f : ℕ → R) (x : R) (a e : ℕ) :
    IsUnit (monic x (modulus (points f a e))) ↔ ∀ i < 2^e, IsUnit (x-f (a+i)) := by
  induction e generalizing a with
  | zero => simp [points,grow,leafVal]
  | succ e ih =>
    rw [points,grow,branchVal,IsUnit.mul_iff]
    exact ((ih a).and (ih (a+2^e))).trans (splitRange (P := fun j => IsUnit (x-f j))).symm

theorem packet_iff (f : ℕ → R) (e : ℕ) :
    IsUnit (packet f e) ↔ ∀ j < side e, ∀ i < side e, IsUnit (f (giant e j)-f i) := by
  simp only [packet,sweep_unit,zero_add,val_full,inner,side]

theorem index {d e : ℕ} (hd : 0<d) (ht : d ≤ side e ^ 2) :
    ∃ j < side e, ∃ i < side e, giant e j = i+d := by
  have hp : 0 < side e := by unfold side;positivity
  let j := (d-1)/side e
  have hj : j<side e := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [← pow_two];omega)
  have hl : side e*j ≤ d-1 := Nat.mul_div_le _ _
  have hu : d-1 < side e*(j+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [Nat.mul_succ] at hu
  refine ⟨j,hj,giant e j-d,?_,?_⟩ <;> rw [giant,Nat.mul_succ] <;> omega

theorem bounds {e i j : ℕ} (hi : i<side e) (hj : j<side e) :
    i < giant e j ∧ giant e j+i ≤ 2*side e ^ 2 := by
  have hl : side e ≤ side e*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
  have hu : side e*(j+1) ≤ side e*side e := Nat.mul_le_mul_left _ hj
  rw [pow_two]
  unfold giant
  omega

theorem fits (n : ℕ) : n < 4*(side (height n.size)^2)^3 := by
  apply (room n).trans_le
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [radius,side,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold height;omega)

def left (a : R) (i : ℕ) := EuclidStrip.binary a (2*i)
def right (a : R) (i : ℕ) := (pair a (2*i)).1
def bag (a : R) (e : ℕ) := packet (left a) e * packet (right a) e

def check (n a : ℕ) :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    let x := (a:ZMod n)
    decide (2<n ∧ n%2=1 ∧ a<n ∧ EuclidStrip.binary x (n-1)=1 ∧ (pair x (n+1)).1=2 ∧
      (bag x (height n.size)).val.Coprime n)
  else false

theorem check_iff {n a : ℕ} (hn : 0<n) :
    check n a=true ↔ 2<n ∧ n%2=1 ∧ a<n ∧ (a:ZMod n)^(n-1)=1 ∧
      (pair (a:ZMod n) (n+1)).1=2 ∧ IsUnit (packet (left (a:ZMod n)) (height n.size)) ∧
        IsUnit (packet (right (a:ZMod n)) (height n.size)) := by
  let : NeZero n := ⟨hn.ne'⟩
  simp only [check,dite_eq_left hn,decide_eq_true_eq,EuclidStrip.binary_eq,
    ← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,bag,IsUnit.mul_iff]

end BitRace.PlusTrace.Duo

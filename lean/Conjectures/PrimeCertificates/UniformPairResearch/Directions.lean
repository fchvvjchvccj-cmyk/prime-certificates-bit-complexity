import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Grid

namespace UniformPair.Reduced

open Finset

variable {a n p r : ℕ}

/-- 边长为 a+1。先约去两坐标的公共部分，再把相反方向合并。 -/
abbrev Direction (a : ℕ) := Bool × Fin a × Fin (a+1)

def ends (d : Direction a) : Grid (a+1) × Grid (a+1) :=
  if d.1 then ((d.2.1.succ, d.2.2), (0,0))
  else ((d.2.2,0), (0,d.2.1.succ))

theorem ends_ne (d : Direction a) : (ends d).1 ≠ (ends d).2 := by
  rcases d with ⟨b,i,j⟩
  cases b <;> simp [ends, Ne.symm (Fin.succ_ne_zero i)]

theorem cancel (cn : r.Coprime n) (cp : r.Coprime p)
    (x y : Grid (a+1)) (h : exponent n p x ≡ exponent n p y [MOD r])
    (u v : Grid (a+1)) (i j : ℕ)
    (hx : x.1.val = i + u.1.val) (hy : y.1.val = i + v.1.val)
    (hx' : x.2.val = j + u.2.val) (hy' : y.2.val = j + v.2.val) :
    exponent n p u ≡ exponent n p v [MOD r] := by
  apply Nat.ModEq.cancel_left_of_coprime ((cn.pow_right i).mul_right (cp.pow_right j))
  unfold exponent at *
  rw [hx,hy,hx',hy', pow_add, pow_add, pow_add, pow_add] at h
  convert h using 1 <;> ring

theorem collision (cn : r.Coprime n) (cp : r.Coprime p)
    (h : ¬ Separates (exponent n p (k := a+1)) r) :
    ∃ d : Direction a, exponent n p (ends d).1 ≡ exponent n p (ends d).2 [MOD r] := by
  unfold Separates Function.Injective at h
  push Not at h
  obtain ⟨x,y,he,ne⟩ := h
  have same (u v : Grid (a+1)) (eq : exponent n p u ≡ exponent n p v [MOD r])
      (hi : v.1.val < u.1.val) (hj : v.2.val ≤ u.2.val) :
      ∃ d : Direction a, exponent n p (ends d).1 ≡ exponent n p (ends d).2 [MOD r] := by
    let d : Direction a := (true, ⟨u.1.val-v.1.val-1,by omega⟩, ⟨u.2.val-v.2.val,by omega⟩)
    refine ⟨d,cancel cn cp u v eq _ _ v.1.val v.2.val ?_ ?_ ?_ ?_⟩ <;>
      simp [d, ends] <;> omega
  have cross (u v : Grid (a+1)) (eq : exponent n p u ≡ exponent n p v [MOD r])
      (hi : v.1.val ≤ u.1.val) (hj : u.2.val < v.2.val) :
      ∃ d : Direction a, exponent n p (ends d).1 ≡ exponent n p (ends d).2 [MOD r] := by
    let d : Direction a := (false, ⟨v.2.val-u.2.val-1,by omega⟩, ⟨u.1.val-v.1.val,by omega⟩)
    refine ⟨d,cancel cn cp u v eq _ _ v.1.val u.2.val ?_ ?_ ?_ ?_⟩ <;>
      simp [d, ends] <;> omega
  rcases lt_trichotomy x.1.val y.1.val with h|h|h
  · exact (le_or_gt x.2.val y.2.val).elim (same y x he.symm h) (cross y x he.symm h.le)
  · have hn : x.2.val ≠ y.2.val := fun e => ne (Prod.ext (Fin.ext h) (Fin.ext e))
    exact (lt_or_gt_of_ne hn).elim (cross x y he h.ge) (cross y x he.symm h.le)
  · exact (le_or_gt y.2.val x.2.val).elim (same x y he h) (cross x y he h.le)

def gap (n p : ℕ) (d : Direction a) : ℕ :=
  let x := exponent n p (ends d).1
  let y := exponent n p (ends d).2
  if x ≤ y then y-x else x-y

def product (n p a : ℕ) := ∏ d : Direction a, gap n p d

theorem divides (cn : r.Coprime n) (cp : r.Coprime p)
    (h : ¬ Separates (exponent n p (k := a+1)) r) : r ∣ product n p a := by
  obtain ⟨d,eq⟩ := collision cn cp h
  apply dvd_trans _ (dvd_prod_of_mem (gap n p) (mem_univ d))
  unfold gap
  dsimp only
  split
  · exact (Nat.modEq_iff_dvd' (by assumption)).mp eq
  · exact (Nat.modEq_iff_dvd' (by omega)).mp eq.symm

theorem positive (hi : Function.Injective (exponent n p (k := a+1))) :
    0 < product n p a := by
  apply prod_pos
  intro d _
  have ne := hi.ne (ends_ne d)
  unfold gap
  dsimp only
  split <;> omega

def mass (b a : ℕ) := b*(a+a)*(2*a*(a+1))

theorem direction_count (a : ℕ) : Fintype.card (Direction a) = 2*a*(a+1) := by
  simp [Direction, mul_assoc]

theorem bound (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n) (a : ℕ) :
    product n p a ≤ 2 ^ mass n.size a := by
  calc
    _ ≤ ∏ _ : Direction a, 2 ^ (n.size*(a+a)) := by
      apply prod_le_prod
      intro d _
      have h1 := exponent_bound hn hp hd (ends d).1
      have h2 := exponent_bound hn hp hd (ends d).2
      unfold gap
      dsimp only
      split <;> omega
    _ = _ := by rw [prod_const, card_univ, direction_count, mass, pow_mul _ _ (2*a*(a+1))]

end UniformPair.Reduced

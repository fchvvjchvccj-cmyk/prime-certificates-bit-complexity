import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Binary

namespace UniformPair.Flow

variable {I : Type} {B : I → ℕ} {G : I → Store} {f g : I → ℕ}

theorem size_sum (x y : ℕ) : (x+y).size ≤ x.size+y.size+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h : x < 2^(x.size+y.size) := Nat.size_le.mp (by omega)
  have k : y < 2^(x.size+y.size) := Nat.size_le.mp (by omega)
  omega

theorem size_prod (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

theorem binaryLoop (a : Bin B G f) (F : I → ℕ → ℕ)
    (init : Bin B G (fun i => F i 0)) {m : I → ℕ} (hm : Bound B m)
    (size : ∀ i n, n ≤ f i → (F i n).size ≤ m i)
    (step : ∀ {J : Type} (e : J → I) (H : J → Store) (n : J → ℕ),
      Extends B G e H → (∀ j, 0 < n j) → (∀ j, n j ≤ f (e j)) →
      Bin (fun j => B (e j)) H n →
      Bin (fun j => B (e j)) H (fun j => F (e j) (n j / 2)) →
      Bin (fun j => B (e j)) H (fun j => F (e j) (n j))) :
    Bin B G (fun i => F i (f i)) := by
  have h := descend (fun i k => F i (high (f i) k)) a.len
    (init.congr (by intro i; rw [high_end le_rfl])) hm
    (fun i k _ => size i _ (high_le _ _)) (by
      intro J e H k ext lt u old
      apply step e H (fun j => high (f (e j)) (k j)) ext _
        (fun j => high_le _ _) ((ext.bin a).highPart u)
      · exact old.congr (by intro j; rw [high_succ])
      · intro j
        exact Nat.div_pos (Nat.lt_size.mp (lt j)) (by positivity))
  exact h.congr (by simp [high_zero])

theorem Bin.half (a : Bin B G f) : Bin B G (fun i => f i / 2) :=
  a.tail.eq (fun _ => bit_tail _)

theorem Bin.pred (a : Bin B G f) : Bin B G (fun i => f i - 1) := by
  apply binaryLoop a (fun _ n => n-1) (Bin.const 0) a.bound
    (fun _ n h => Nat.size_le_size ((Nat.sub_le _ _).trans h))
  intro J e H n ext pos _ curr old
  apply Bin.congr (Bit.choose curr.odd curr.half.double
    (Bin.bit (x := fun _ => true) (Can.const _) old))
  intro j
  have hh := Nat.bodd_add_div2 (n j)
  have := pos j
  rw [Nat.div2_val] at hh
  rw [Nat.bit_val]
  cases ho : (n j).bodd <;> rw [ho] at hh <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem Bin.add (a : Bin B G f) (b : Bin B G g) : Bin B G (fun i => f i + g i) := by
  let F := fun i k => high (f i) k + high (g i) k
  have run := descend F (a.len.add b.len)
    ((Bin.const 0).congr (by
      intro i
      unfold F
      rw [high_end (by omega), high_end (by omega)]))
    ((a.bound.add b.bound).add (Bound.const 1))
    (fun i k _ => (Nat.size_le_size (Nat.add_le_add (high_le _ _) (high_le _ _))).trans
      (size_sum (f i) (g i))) (by
      intro J e H k ext _ u old
      have x := ((ext.bin a).highPart u).odd
      have y := ((ext.bin b).highPart u).odd
      have even := Bin.bit x old
      apply (Bit.choose y even.succ even).congr
      intro j
      have h := roundBit (f (e j)) (k j)
      have h' := roundBit (g (e j)) (k j)
      dsimp only [F]
      rw [Nat.bit_val]
      cases hy : (high (g (e j)) (k j)).bodd <;> rw [hy] at h' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Bool.toNat_false] at h' ⊢ <;> omega)
  exact run.congr (by simp [F, high_zero])

/-- 将差加一后再截断。这样即便高位已经下溢，也能正确更新低一位。 -/
theorem Bin.sub (a : Bin B G f) (b : Bin B G g) : Bin B G (fun i => f i - g i) := by
  let F := fun i k => high (f i) k + 1 - high (g i) k
  have run := descend F (a.len.add b.len)
    ((Bin.const 1).congr (by
      intro i
      unfold F
      rw [high_end (by omega), high_end (by omega)]))
    (a.bound.add (Bound.const 2)) (by
      intro i k _
      have small : F i k ≤ f i + 1 :=
        (Nat.sub_le _ _).trans (Nat.add_le_add_right (high_le _ _) _)
      exact (Nat.size_le_size small).trans (size_sum _ _)) (by
      intro J e H k ext _ u old
      have x := ((ext.bin a).highPart u).odd
      have y := ((ext.bin b).highPart u).odd
      have mid := (Bin.bit x old).pred
      apply (Bit.choose y mid.pred mid).congr
      intro j
      have h := roundBit (f (e j)) (k j)
      have h' := roundBit (g (e j)) (k j)
      dsimp only [F]
      rw [Nat.bit_val]
      have hb : (high (f (e j)) (k j)).bodd.toNat ≤ 1 := by
        cases (high (f (e j)) (k j)).bodd <;> decide
      cases hy : (high (g (e j)) (k j)).bodd <;> rw [hy] at h' <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Bool.toNat_false] at h' ⊢ <;> omega)
  apply run.pred.congr
  intro i
  simp only [F, high_zero]
  omega

theorem Bin.le (a : Bin B G f) (b : Bin B G g) : Bit B G (fun i => decide (f i ≤ g i)) :=
  (a.sub b).zero.eqv (by simp [Nat.sub_eq_zero_iff_le])

theorem Bin.equal (a : Bin B G f) (b : Bin B G g) : Bit B G (fun i => decide (f i = g i)) :=
  ((a.le b).and (b.le a)).eqv (by intro i; apply Bool.eq_iff_iff.mpr; simp [le_antisymm_iff])

theorem Bin.mul (a : Bin B G f) (b : Bin B G g) : Bin B G (fun i => f i * g i) := by
  apply binaryLoop a (fun i n => n * g i) ((Bin.const 0).congr (by simp))
    (a.bound.add b.bound)
    (fun i n hn => (Nat.size_le_size (Nat.mul_le_mul_right _ hn)).trans (size_prod _ _))
  intro J e H n ext _ _ curr old
  apply (curr.odd.choose (old.double.add (ext.bin b)) old.double).congr
  intro j
  have h := congrArg (fun m : ℕ => m * g (e j)) (Nat.bodd_add_div2 (n j))
  rw [Nat.div2_val, add_mul, mul_assoc] at h
  cases h' : (n j).bodd <;> rw [h'] at h <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Bool.toNat_false,
      zero_mul, one_mul] at h ⊢ <;> omega


theorem div_digit (x y : ℕ) :
    x / y = if y = 0 then 0 else
      let q := 2 * (x / 2 / y)
      if (q + 1) * y ≤ x then q + 1 else q := by
  split
  · subst y; simp
  · rename_i h
    have hy := Nat.pos_of_ne_zero h
    have eq : x / 2 / y = x / y / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    rw [eq]
    simp only [← Nat.le_div_iff_mul_le hy]
    split <;> omega

theorem Bin.div (a : Bin B G f) (b : Bin B G g) : Bin B G (fun i => f i / g i) := by
  apply binaryLoop a (fun i n => n / g i) ((Bin.const 0).congr (by simp)) a.bound
    (fun _ n hn => Nat.size_le_size ((Nat.div_le_self _ _).trans hn))
  intro J e H n ext _ _ curr old
  have d := ext.bin b
  have lo := old.double
  apply (d.zero.choose (Bin.const 0)
    (((lo.succ.mul d).le curr).choose lo.succ lo)).congr
  intro j
  simp only [decide_eq_true_eq]
  exact (div_digit _ _).symm

theorem Bin.mod (a : Bin B G f) (b : Bin B G g) : Bin B G (fun i => f i % g i) :=
  (a.sub (b.mul (a.div b))).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)

theorem Unary.bin (a : Unary B G f) : Bin B G f := by
  have run := descend (fun i k => f i - k) a
    ((Bin.const 0).congr (by simp)) a.bound (by
      intro i k _
      exact Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt Nat.lt_two_pow_self)) (by
      intro J e H k _ h _ old
      apply old.succ.congr
      intro j
      have := h j
      omega)
  exact run

theorem Bin.size (a : Bin B G f) : Bin B G (fun i => (f i).size) := a.len.bin

theorem Bin.toUnary (a : Bin B G f) (bound : Bound B f) (base : Unary B G B) :
    Unary B G f := by
  obtain ⟨r,hr,le⟩ := Unary.cap bound base
  let F := fun i k => marks (f i - k)
  have init : Can B G (fun i => F i (r i)) := (Can.const []).eq
    (by intro i; simp [F, Nat.sub_eq_zero_of_le (le i), marks])
  refine down (F := F) hr init bound (fun i k _ => (marklen _).le.trans (Nat.sub_le _ _)) ?_
  intro J e H k ext _ uk old
  have cmp := (ext.bin a).le uk.bin
  apply (Can.ite cmp old (old.push false)).eq
  intro j
  dsimp only [F]
  split
  · rename_i h
    rw [decide_eq_true_eq] at h
    rw [show f (e j) - (k j+1) = f (e j)-k j by omega]
  · rename_i h
    rw [decide_eq_true_eq] at h
    unfold marks
    rw [show f (e j) - k j = f (e j)-(k j+1)+1 by omega, List.replicate_succ]

theorem size_power (x e : ℕ) : (x^e).size ≤ x.size * e + 1 := by
  induction e with
  | zero => rw [pow_zero, mul_zero]; exact le_rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (size_prod _ _).trans (by omega)

theorem Bin.pow (a : Bin B G f) (b : Unary B G g) : Bin B G (fun i => f i ^ g i) := by
  have run := descend (fun i k => f i ^ (g i - k)) b ((Bin.const 1).congr (by simp))
    ((a.bound.mul b.bound).add (Bound.const 1))
    (fun i k _ => (size_power _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)) (by
      intro J e H k ext h _ old
      apply (old.mul (ext.bin a)).congr
      intro j
      rw [← pow_succ, show g (e j) - (k j+1) + 1 = g (e j) - k j by have := h j; omega])
  exact run

end UniformPair.Flow

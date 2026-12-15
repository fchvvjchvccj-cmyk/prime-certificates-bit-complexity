import RaceBatchTree

/-! 将同一个中心左右的两项配成平方差。只在树根做一次互素检查。 -/
namespace BitRace.PlusTrace.Batch
variable {R : Type} [CommRing R]

def babies (f g : ℕ → R) (a e : ℕ) :=
  grow (fun i => branch (.leaf (f i)) (.leaf (g i))) a e

theorem babies_unit (f g : ℕ → R) (x : R) (a e : ℕ) :
    IsUnit (monic x (modulus (babies f g a e))) ↔
    ∀ i < 2^e, IsUnit (x-f (a+i)) ∧ IsUnit (x-g (a+i)) := by
  induction e generalizing a with
  | zero => simp [babies,grow,branchVal,leafVal,IsUnit.mul_iff]
  | succ e ih =>
    rw [babies,grow,branchVal,IsUnit.mul_iff]
    exact ((ih a).and (ih (a+2^e))).trans
      (splitRange (P := fun j => IsUnit (x-f j) ∧ IsUnit (x-g j))).symm

def center (D k j : ℕ) := D*(k+j*(2*k))
def off (D i r : ℕ) := D*i+r
def span (D k : ℕ) := D*(k*(2*k))
def pairOK (n x y : ℕ) := (x-y).Coprime n ∧ (x+y).Coprime n

def sq (n a : ℕ) : ZMod n := (a : ZMod n)^2
def product (n D e : ℕ) : ZMod n :=
  let f := fun i => sq n (off D i 1)
  let g := fun i => sq n (off D i (D-1))
  let t := points (fun j => sq n (center D (2^e) j)) 0 e
  sweep t (full (modulus (babies f g 0 e)))

def check (n D e : ℕ) : Bool := decide ((product n D e).val.Coprime n)

theorem unitPair (n x y : ℕ) (hy : y ≤ x) :
    IsUnit (sq n x-sq n y) ↔ pairOK n x y := by
  rw [sq,sq,sq_sub_sq,IsUnit.mul_iff,← Nat.cast_sub hy,← Nat.cast_add,
    ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime]
  exact and_comm

theorem bounds {D k i j r : ℕ} (hi : i < k) (hj : j < k) (hr : r < D) :
    off D i r < center D k j ∧ center D k j+off D i r < span D k := by
  have h₁ := Nat.mul_le_mul_left D hi
  have h₂ := Nat.mul_le_mul_right (2*k) hj
  have h₃ := Nat.mul_le_mul_left D (show k+j*(2*k)+k ≤ k*(2*k) by
    rw [Nat.succ_mul] at h₂;omega)
  have h₄ := Nat.mul_le_mul_left D (show k ≤ k+j*(2*k) by omega)
  rw [Nat.mul_succ] at h₁
  rw [Nat.mul_add D (k+j*(2*k))] at h₃
  unfold off center span
  omega

theorem check_iff {n D e : ℕ} (hn : 0<n) (hd : 2 ≤ D) :
    check n D e = true ↔ ∀ j < 2^e, ∀ i < 2^e,
      pairOK n (center D (2^e) j) (off D i 1) ∧
      pairOK n (center D (2^e) j) (off D i (D-1)) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [check,decide_eq_true_eq,← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,product]
  rw [sweep_unit]
  simp only [zero_add,val_full,babies_unit]
  exact forall_congr' fun j => forall_congr' fun hj =>
    forall_congr' fun i => forall_congr' fun hi =>
      and_congr (unitPair _ _ _ (bounds hi hj (by omega : 1 < D)).1.le)
        (unitPair _ _ _ (bounds hi hj (by omega : D-1 < D)).1.le)

end BitRace.PlusTrace.Batch

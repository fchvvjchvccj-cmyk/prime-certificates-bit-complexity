import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Countdown

namespace UniformPair.Flow

variable {I J : Type} {B : I → ℕ} {G : I → Store} {f g r : I → ℕ}
  {x y : I → Bool}

abbrev Bin (B : I → ℕ) (G : I → Store) (f : I → ℕ) :=
  Can B G (fun i => (f i).bits)

abbrev Bit (B : I → ℕ) (G : I → Store) (f : I → Bool) :=
  Can B G (fun i => flag (f i))

theorem Extends.bin {e : J → I} {H : J → Store} (a : Extends B G e H) (h : Bin B G f) :
    Bin (fun j => B (e j)) H (fun j => f (e j)) := a h

theorem Extends.un {e : J → I} {H : J → Store} (a : Extends B G e H) (h : Unary B G f) :
    Unary (fun j => B (e j)) H (fun j => f (e j)) := a h

theorem Bit.eqv (a : Bit B G x) (e : ∀ i, x i = y i) : Bit B G y := funext e ▸ a

theorem Bit.not (a : Bit B G x) : Bit B G (fun i => !(x i)) :=
  (Can.ite a (Can.const (flag false)) (Can.const (flag true))).eq
    (by intro i; dsimp only; cases x i <;> rfl)

theorem Bit.and (a : Bit B G x) (b : Bit B G y) : Bit B G (fun i => x i && y i) :=
  (Can.ite a b (Can.const (flag false))).eq (by intro i; dsimp only; cases x i <;> rfl)

theorem Bit.choose (a : Bit B G x) (b : Bin B G f) (c : Bin B G g) :
    Bin B G (fun i => if x i then f i else g i) :=
  (Can.ite a b c).eq (by intro i; dsimp only; split <;> rfl)

theorem Unary.const (n : ℕ) : Unary B G (fun _ => n) := Can.const _

theorem Unary.congr (a : Unary B G f) (e : ∀ i, f i = g i) : Unary B G g := funext e ▸ a

theorem Unary.cap (h : Bound B f) (b : Unary B G B) :
    ∃ r : I → ℕ, Unary B G r ∧ ∀ i, f i ≤ r i := by
  obtain ⟨d,hd⟩ := h
  suffices ∀ k : ℕ, Unary B G (fun i => (B i + 2)^k) from ⟨_,this d,hd⟩
  intro k
  induction k with
  | zero => simpa using (Unary.const (B := B) (G := G) 1)
  | succ k ih => simp only [pow_succ]; exact Unary.mul ih (Unary.add b (Unary.const 2))

theorem Bin.congr (h : Bin B G f) (e : ∀ i, f i = g i) : Bin B G g := funext e ▸ h

theorem Bin.const (n : ℕ) : Bin B G (fun _ => n) := Can.const _

theorem Bin.len (a : Bin B G f) : Unary B G (fun i => (f i).size) :=
  Unary.congr (Can.length a) (fun _ => bitlen _)

theorem Bin.bound (a : Bin B G f) : Bound B (fun i => (f i).size) := a.len.bound

theorem Bin.zero (a : Bin B G f) : Bit B G (fun i => decide (f i = 0)) := by
  apply (a.branch Option.isSome (Can.const (flag false)) (Can.const (flag true))).eq
  intro i
  have h : (f i).bits.length = (f i).size := bitlen _
  cases eq : (f i).bits with
  | nil =>
    rw [eq, List.length_nil] at h
    simp [Nat.size_eq_zero.mp h.symm]
  | cons b l =>
    rw [eq, List.length_cons] at h
    have ne := (Nat.size_pos.mp (show 0 < (f i).size by omega)).ne'
    simp [ne]

theorem Bin.odd (a : Bin B G f) : Bit B G (fun i => (f i).bodd) := by
  apply (a.branch (fun v => v.getD false) (Can.const (flag true)) (Can.const (flag false))).eq
  intro i
  dsimp only
  induction f i using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, Nat.bodd_bit]
    cases b <;> rfl

theorem Bin.bit (b : Bit B G x) (a : Bin B G f) :
    Bin B G (fun i => Nat.bit (x i) (f i)) := by
  apply (Can.ite b (a.push true) (Can.ite a.zero (Can.const []) (a.push false))).eq
  intro i
  dsimp only
  cases x i
  · by_cases h : f i = 0
    · rw [h]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, h, Nat.bits_append_bit _ _ (fun he => (h he).elim)]
  · exact (Nat.bits_append_bit _ _ (fun _ => rfl)).symm

theorem Bin.double (h : Bin B G f) : Bin B G (fun i => 2*f i) :=
  (Bin.bit (x := fun _ => false) (Can.const _) h).congr (by simp [Nat.bit_val])

def high (n i : ℕ) := n / 2^i

theorem high_zero (n : ℕ) : high n 0 = n := by simp [high]

theorem high_succ (n i : ℕ) : high n (i+1) = high n i / 2 := by
  rw [high, high, Nat.div_div_eq_div_mul, pow_succ]

theorem high_le (n i : ℕ) : high n i ≤ n := Nat.div_le_self _ _

theorem high_end {n k : ℕ} (h : n.size ≤ k) : high n k = 0 :=
  Nat.div_eq_of_lt (Nat.size_le.mp h)

theorem bit_tail (n : ℕ) : n.bits.tail = (n / 2).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, ← Nat.div2_val, Nat.div2_bit]; rfl

theorem Bin.highPart (a : Bin B G f) (b : Unary B G g) :
    Bin B G (fun i => high (f i) (g i)) := by
  apply (Can.drop a b).eq
  intro i
  dsimp only
  induction g i with
  | zero => simp [high_zero]
  | succ k ih => rw [← List.tail_drop, ih, bit_tail, high_succ]

theorem descend (F : I → ℕ → ℕ) (u : Unary B G r)
    (init : Bin B G (fun i => F i (r i))) {m : I → ℕ} (hm : Bound B m)
    (size : ∀ i k, k ≤ r i → (F i k).size ≤ m i)
    (step : ∀ {J : Type} (e : J → I) (H : J → Store) (k : J → ℕ),
      Extends B G e H → (∀ j, k j < r (e j)) → Unary (fun j => B (e j)) H k →
      Bin (fun j => B (e j)) H (fun j => F (e j) (k j+1)) →
      Bin (fun j => B (e j)) H (fun j => F (e j) (k j))) :
    Bin B G (fun i => F i 0) :=
  down (F := fun i k => (F i k).bits) u init hm
    (by intro i k h; rw [bitlen]; exact size i k h) step

theorem roundBit (n k : ℕ) :
    2 * high n (k+1) + (high n k).bodd.toNat = high n k := by
  rw [high_succ, add_comm, ← Nat.div2_val, Nat.bodd_add_div2]

theorem Bin.succ (a : Bin B G f) : Bin B G (fun i => f i + 1) := by
  let F := fun i k => high (f i) k + 1
  have init : Bin B G (fun i => F i (f i).size) :=
    (Bin.const 1).congr (by intro i; simp [F, high_end le_rfl])
  have h := descend F a.len init (a.bound.add (Bound.const 1)) (by
    intro i k _
    apply Nat.size_le.mpr
    have hh := high_le (f i) k
    have ht : f i < 2^(f i).size := Nat.size_le.mp le_rfl
    have hp := Nat.one_le_pow (f i).size 2 (by decide)
    dsimp [F]; rw [pow_succ]; omega) (by
    intro J e H k ext _ uk old
    have n := ext.bin a
    have z := (n.highPart uk).odd
    have tail := n.highPart (Unary.add uk (Unary.const 1))
    apply Bin.congr (Bin.bit z.not (Bit.choose z old tail))
    intro j
    have hb := roundBit (f (e j)) (k j)
    dsimp [F]
    rw [Nat.bit_val]
    cases hx : (high (f (e j)) (k j)).bodd <;> rw [hx] at hb <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
        Bool.false_eq_true, ↓reduceIte] at * <;> omega)
  exact h.congr (by simp [F, high_zero])

end UniformPair.Flow

import tools.e3.DuoClock

/-! 四次平方差分可以恢复乘积。只从同一模数、同一短字树收集输入时，须另核算密度。 -/
namespace BitRace.Replay.Composite.DuoStop

namespace Density
open Finset
variable {n b m x y t : ℕ}

def residue (n x : ℕ) := (x:ZMod n)^2

theorem difference (n t x y : ℕ) :
    residue n (t+x+y) + residue n t - residue n (t+x) - residue n (t+y) =
      (↑(2*(x*y):ℕ) : ZMod n) := by
  unfold residue
  push_cast
  ring

theorem recover (hb : 2*m+1 < n.size) (hx : x < 2^m) (hy : y < 2^m) :
    (residue n (t+x+y) + residue n t - residue n (t+x) - residue n (t+y)).val/2 = x*y := by
  have lim : 2*(x*y) < n := by
    apply lt_of_lt_of_le _ (Nat.lt_size.mp hb)
    rw [pow_succ',mul_comm 2 m,pow_mul,sq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le hx hy.le (by positivity)) (by decide)
  rw [difference,ZMod.val_natCast_of_lt lim,Nat.mul_div_cancel_left _ (by decide)]

theorem words {A : Finset Bits} (len : ∀ z ∈ A, z.length = WordScan.width b) :
    A.card ≤ 2^(WordScan.width b+1) := by
  rw [← card_range (2^(WordScan.width b+1))]
  apply card_le_card_of_injOn OrderSample.base _ OrderSample.base_inj.injOn
  intro z hz
  apply mem_range.mpr
  apply Nat.size_le.mp
  rw [← Nat.size_eq_bits_len, OrderSample.base_bits,List.length_append,len z hz]
  simp

private theorem growth {k : ℕ} (lo : 16 ≤ k) : 64*(k+1) ≤ 2^k := by
  induction k,lo using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem small (hb : 131072 ≤ b) : 64*b.size ≤ b := by
  have hi : 16 < b.size := Nat.lt_size.mpr (by norm_num;omega)
  have g := growth (show 16 ≤ b.size-1 by omega)
  have := Nat.lt_size.mp (show b.size-1 < b.size by omega)
  omega

theorem reached {A : Finset Bits} (len : ∀ z ∈ A, z.length = WordScan.width b)
    (inputs : Bits → Finset ℕ) (cap : ∀ z ∈ A, (inputs z).card ≤ b^2) :
    (A.biUnion inputs).card ≤ 2^(WordScan.width b+1+b.size*2) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ A, b^2 := sum_le_sum cap
    _ = A.card*b^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul (words len) (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)

/-- 即使不要求另外两个角点也来自表中，仅用两条边已经能给上界。 -/
theorem pairs {A S : Finset ℕ} {D : Finset (ℕ × ℕ)}
    (points : ∀ z ∈ D, ∃ t ∈ A, t+z.1 ∈ S ∧ t+z.2 ∈ S) :
    D.card ≤ A.card * S.card^2 := by
  let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun z => (z.2.1-z.1,z.2.2-z.1)
  have sub : D ⊆ (A ×ˢ (S ×ˢ S)).image f := by
    intro z hz
    obtain ⟨t,ht,hx,hy⟩ := points z hz
    exact mem_image.mpr ⟨(t,t+z.1,t+z.2),mem_product.mpr
      ⟨ht,mem_product.mpr ⟨hx,hy⟩⟩,by simp [f]⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_product,sq]))

theorem sparse (hb : 131072 ≤ b) (hm : m = (b-2)/2)
    {A : Finset Bits} (len : ∀ z ∈ A, z.length = WordScan.width b)
    (inputs : Bits → Finset ℕ) (cap : ∀ z ∈ A, (inputs z).card ≤ b^2)
    {anchors : Finset ℕ} (hA : anchors.card ≤ 2^(m/8)) {D : Finset (ℕ × ℕ)}
    (points : ∀ z ∈ D, ∃ t ∈ anchors, t+z.1 ∈ A.biUnion inputs ∧ t+z.2 ∈ A.biUnion inputs) :
    2^((m+99)/100)*D.card < 2^(2*m) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ((pairs points).trans
    (Nat.mul_le_mul hA (Nat.pow_le_pow_left (reached len inputs cap) _))))
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have := small hb
  unfold WordScan.width
  omega

theorem threshold {D : Finset (ℕ × ℕ)}
    (low : 2^((m+99)/100)*D.card < 2^(2*m)) :
    (D.card : ℝ) / 2^(2*m) < (2:ℝ)^(-(m:ℝ)/100) := by
  have h : (2:ℝ)^((m+99)/100)*(D.card:ℝ) < 2^(2*m) := by exact_mod_cast low
  have le : (m:ℝ)/100 ≤ ↑((m+99)/100:ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : m ≤ ((m+99)/100)*100)
  calc
    _ < (2:ℝ)^(-↑((m+99)/100:ℕ) : ℝ) := by
      rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,← one_div,div_lt_div_iff₀
        (by positivity) (by positivity),one_mul,mul_comm]
      exact h
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

variable {M c : ℕ} {S : Type}
  {e : EF.Criterion.MulDigit.Lane 16384 ≃ EF.Criterion.Sweep.Column (EF.Criterion.MulDigit.width 16384)}
  {d : EF.Criterion.Mont.Ext 16384}

/-- 同一模数的真实后继。每条叶只要求所收集的不同输入个数不超过实际步数。 -/
theorem job (J : Dispatch.Job e d M S) (hn : 131072 ≤ n.size) (hc : c ≤ n.size)
    (ok : J.Remaining n c) (hm : m = (n.size-2)/2)
    {A : Finset Bits} (hit : ∀ z ∈ A, Dispatch.reached 16384 M n z)
    (inputs : Bits → Finset ℕ) (paid : ∀ z ∈ A, (inputs z).card ≤ J.steps n z)
    {anchors : Finset ℕ} (hA : anchors.card ≤ 2^(m/8)) {D : Finset (ℕ × ℕ)}
    (points : ∀ z ∈ D, ∃ t ∈ anchors, t+z.1 ∈ A.biUnion inputs ∧ t+z.2 ∈ A.biUnion inputs) :
    (D.card : ℝ) / 2^(2*m) < (2:ℝ)^(-(m:ℝ)/100) := by
  apply threshold
  apply sparse hn hm (fun z hz => (hit z hz).2.2.1) inputs _ hA points
  intro z hz
  have lim := ok z (hit z hz)
  have := CM.U_upper n.size
  have := CM.V_le_U n.size
  have := WordScan.width_small (by omega : 256 ≤ n.size)
  have room : 131072*n.size ≤ n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn
  exact (paid z hz).trans (by omega)

end Density

end BitRace.Replay.Composite.DuoStop

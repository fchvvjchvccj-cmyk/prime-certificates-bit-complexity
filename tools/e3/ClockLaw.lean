import tools.e3.QuartExit
import BitRace.Replay.Composite.Columns
namespace BitRace.Replay.Composite.Clock
open Columns Finset

/-- 生存人数。用自然数截断减法，先加再减。 -/
def h : ℕ → ℕ
  | 0 => 4096
  | j+1 => h j + (243*h j + 4095)/4096 - 405

theorem last : h 16 = 0 := by decide +kernel

theorem recH (j : ℕ) : h (j+1) = h j + (243*h j + 4095)/4096 - 405 := rfl

theorem down (j : ℕ) : h (j+1) ≤ h j ∧ h j ≤ 4096 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have t := ih.1.trans ih.2
    exact ⟨by rw [recH (j+1)]; omega,t⟩

theorem quota (j : ℕ) : 4096*(h j-h (j+1)) + 243*h j ≤ 405*4096 := by
  have := down j
  rw [recH j]
  omega

def pick (i : ℕ) := Nat.find (show ∃ j, h j ≤ i from ⟨16,by rw [last];omega⟩)
theorem tail (i j : ℕ) : j < pick i ↔ i < h j := by
  have a : h (pick i) ≤ i := Nat.find_spec (show ∃ k, h k ≤ i from ⟨16,by rw [last];omega⟩)
  have m : Antitone h := antitone_nat_of_succ_le (fun k => (down k).1)
  constructor
  · intro lt
    by_contra! bad
    exact lt.not_ge (Nat.find_min' _ bad)
  · intro lt
    exact lt_of_not_ge (fun e => lt.not_ge ((m e).trans a))

theorem range_pick (i : ℕ) (hi : i < 4096) : 1 ≤ pick i ∧ pick i ≤ 16 := by
  have a := tail i 0
  have b := tail i 16
  rw [last] at b
  exact ⟨a.mpr hi,by omega⟩

def avg (f : ℕ → ℚ) : ℚ := (∑ i ∈ range 4096, f i) / 4096

theorem avg_le {f g : ℕ → ℚ} (e : ∀ i < 4096, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i hi => e i (mem_range.mp hi))) (by norm_num)

theorem constant (x : ℚ) : avg (fun _ => x) = x := by
  rw [avg,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem alive (j : ℕ) : avg (fun i => if j < pick i then 1 else 0) = h j / (4096:ℚ) := by
  have e : (range 4096).filter (fun i => j < pick i) = range (h j) := by
    ext i
    simp only [mem_filter,mem_range,tail]
    have := (down j).2
    omega
  rw [avg,← sum_filter,e,sum_const,card_range,nsmul_eq_mul,mul_one]

def charge (B : ℚ) (D x i : ℕ) : ℚ :=
  min x (pick i * D) + if pick i * D ≤ x then B else 0

theorem node (B : ℚ) (D j : ℕ) (hd : 0 < D) :
    avg (charge B D ((j+1)*D)) = avg (charge B D (j*D)) +
      D * ((h j:ℚ)/4096) + B * ((h j:ℚ)/4096 - h (j+1)/4096) := by
  rw [← alive,← alive]
  have e (i : ℕ) : charge B D ((j+1)*D) i = charge B D (j*D) i +
      D * (if j < pick i then (1:ℚ) else 0) + B *
      ((if j < pick i then (1:ℚ) else 0) - if j+1 < pick i then 1 else 0) := by
    unfold charge
    by_cases a : pick i ≤ j
    · have b := Nat.mul_le_mul_right D a
      have c := Nat.mul_le_mul_right D (show pick i ≤ j+1 by omega)
      rw [min_eq_right c,min_eq_right b,ite_eq_left b,ite_eq_left c,ite_eq_right (by omega : ¬j < pick i),
        ite_eq_right (by omega : ¬j+1 < pick i)]
      ring
    have b := Nat.mul_lt_mul_of_pos_right (show j < pick i by omega) hd
    rw [min_eq_left b.le,ite_eq_right b.not_ge,ite_eq_left (by omega : j < pick i)]
    by_cases c : j+1 < pick i
    · have g := Nat.mul_lt_mul_of_pos_right c hd
      rw [min_eq_left g.le,ite_eq_right g.not_ge,ite_eq_left c,Nat.succ_mul]
      push_cast
      ring
    rw [show pick i = j+1 by omega,min_self,ite_eq_left le_rfl,ite_eq_right (lt_irrefl _),Nat.succ_mul]
    push_cast
    ring
  unfold avg
  simp only [e,sum_add_distrib,← mul_sum, sum_sub_distrib]
  ring

theorem grid {B : ℚ} {D : ℕ} (hb : 0 ≤ B) (hd : 0 < D)
    (ratio : 243*B ≤ 4096*D) (j : ℕ) : avg (charge B D (j*D)) ≤ 5/3*(j*D:ℕ) := by
  induction j with
  | zero =>
    rw [zero_mul,Nat.cast_zero,mul_zero,← constant 0]
    apply avg_le
    intro i hi
    have t := Nat.mul_pos (range_pick i hi).1 hd
    simp [charge,t.not_ge]
  | succ j ih =>
    rw [node _ _ _ hd,Nat.succ_mul]
    push_cast at ih ⊢
    have t : 4096*((h j:ℚ)-h (j+1)) + 243*h j ≤ 405*4096 := by
      have u : 4096*(((h j-h (j+1):ℕ)):ℚ) + 243*h j ≤ 405*4096 := by exact_mod_cast quota j
      rwa [Nat.cast_sub (down j).1] at u
    have pos : (0:ℚ) ≤ 5*4096-3*h j := by
      have a : (h j:ℚ) ≤ 4096 := by exact_mod_cast (down j).2
      linarith
    linarith only [ih,mul_le_mul_of_nonneg_left t hb,mul_le_mul_of_nonneg_right ratio pos]

theorem pointwise {B : ℚ} {D : ℕ} (hb : 0 ≤ B) (hd : 0 < D)
    (ratio : 243*B ≤ 4096*D) (x : ℕ) : avg (charge B D x) ≤ 5/3*x := by
  let j := x/D
  have l : j*D ≤ x := Nat.div_mul_le_self _ _
  have a : avg (charge B D x) ≤ avg (fun i => charge B D (j*D) i + ((x:ℚ)-↑(j*D))) := by
    apply avg_le
    intro i _
    have e : pick i*D ≤ x ↔ pick i*D ≤ j*D := by
      constructor
      · intro hx
        exact Nat.mul_le_mul_right D ((Nat.le_div_iff_mul_le hd).mpr hx)
      · exact fun hx => hx.trans l
    unfold charge
    rw [if_congr e rfl rfl]
    have t : (min x (pick i*D):ℕ) + j*D ≤ min (j*D) (pick i*D)+x := by omega
    have t' : (↑(min x (pick i*D)):ℚ) + ↑(j*D) ≤ ↑(min (j*D) (pick i*D))+ (x:ℚ) :=
      by exact_mod_cast t
    linarith only [t']
  have c := constant ((x:ℚ)-↑(j*D))
  have g := grid hb hd ratio j
  have l' : (↑(j*D):ℚ) ≤ x := by exact_mod_cast l
  unfold avg at *
  rw [sum_add_distrib,add_div,c] at a
  linarith

end BitRace.Replay.Composite.Clock

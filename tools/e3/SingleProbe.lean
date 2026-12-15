import RaceStripScan

/-! 对五行筛使用的正负线性式分别排除平方，另处理还原平凡因子的情形。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.PlusTrace.Band (proper)
variable {n M r q z a b c : ℕ}

theorem plus (hr : 0 < r) (hq : 0 < q) (h : r ≤ q*n)
    (miss : proper n (r/q) = false) :
    probe n M r q true (r+q*n) = false := by
  have eq : (r+q*n)^2 - 4*r*q*n = (q*n-r)^2 := by
    have : 4*r*q*n ≤ (r+q*n)^2 := by nlinarith [sq_nonneg ((q:ℤ)*n-r)]
    zify [h,this];ring
  simp only [probe,ite_true,hr.ne',ite_false,eq,unpack]
  have hp : (r+q*n+(q*n-r))/2/q = n := by
    rw [show r+q*n+(q*n-r) = 2*(q*n) by omega,Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ hq]
  have hs : (r+q*n-(q*n-r))/2/q = r/q := by
    rw [show r+q*n-(q*n-r) = 2*r by omega,Nat.mul_div_cancel_left _ (by decide)]
  simp [hp,hs,miss,show proper n n = false by simp [proper]]

theorem minus (hr : 0 < r) (h : r ≤ n) (g : gap z M = n-r)
    (miss : proper n r = false) : probe n M r 1 false z = false := by
  have eq : (n-r)^2+4*r*1*n = (n+r)^2 := by zify [h];ring
  simp only [probe,Bool.false_eq_true,ite_false,hr.ne',g,eq,unpack,Nat.div_one]
  have hp : (n+r+(n-r))/2 = n := by omega
  have hs : (n+r-(n-r))/2 = r := by omega
  simp [hp,hs,miss,show proper n n = false by simp [proper]]

theorem noPlus (hr : 0 < r) (no : ∀ t : ℕ, t^2+4*r*q*n ≠ z^2) :
    probe n M r q true z = false := by
  simp only [probe,hr.ne',ite_false,ite_true]
  split
  next h =>
    have le := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    apply Bool.and_eq_false_iff.mpr
    left
    rw [beq_eq_false_iff_ne,← sq]
    intro eq
    exact no _ (by rw [eq,Nat.sub_add_cancel le])
  · rfl

theorem noMinus (hr : 0 < r) (g : gap z M = a) (no : ∀ t : ℕ, t^2 ≠ a^2+4*r*q*n) :
    probe n M r q false z = false := by
  simp only [probe,Bool.false_eq_true,ite_false,hr.ne',g]
  split
  · apply Bool.and_eq_false_iff.mpr
    left
    rw [beq_eq_false_iff_ne,← sq]
    exact no _
  · rfl

theorem nsFive (t : ZMod 5) : t^2 ≠ 3 := by revert t;decide
theorem nsSeven (t : ZMod 7) : t^2 ≠ 3 := by revert t;decide

end BitRace.Replay.Composite.SingleLate

import BitRace.Replay.FactorTable

/-! 试除循环的精确执行。设 x=D^i z 且 D 不整除 z。
    完整试除 i 次，额外一次探测和一次末块提交，均为同宽往返。
    后继状态可直接使用商、已认证因子及尚未覆盖的末块。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

variable {S : Type} (exit : Digit K → S) (L : S → Cmd S)
  {u a b : Bits} {tree : Tree} {i z : ℕ} {D m : Digit K} {mode : Mode}

def bill (K N i : ℕ) := (i+2)*Sweep.cost (wide K) N

theorem loop (hD : 0 < D.val) (last : mode ≠ .last) (eq : x = D.val^i*z)
    (hp : 0 < t) (fit : t*x < (2^K)^N) (hz : ¬ D.val ∣ z)
    (low : m.val = Nat.gcd D.val z)
    (r : Runs L (exit m) u
      (stack (candidate e d N n X z (m.val*(D.val^i*t)) m) a) b tree) :
    Runs (table e d exit L) (loc exit (.done (done mode D x))) u
      (stack (candidate e d N n X x t D) a) b
      (timed ((i+1)*Sweep.cost (wide K) N) tree) := by
  have hz' : 0 < z := Nat.pos_of_ne_zero (by rintro rfl;exact hz (dvd_zero _))
  induction i generalizing x t mode with
  | zero =>
    rw [pow_zero,one_mul] at eq r
    subst x
    have val : digit K (D.val.gcd z) = m := by
      rw [← low]
      exact Fin.ext (Nat.mod_eq_of_lt m.isLt)
    rw [finish exit last hz hD,val,zero_add,one_mul]
    have top : z < (2^K)^N := (Nat.le_mul_of_pos_left _ hp).trans_lt fit
    have size : m.val*t < (2^K)^N := by
      rw [low,mul_comm]
      exact (Nat.mul_le_mul_left t (Nat.le_of_dvd hz' (Nat.gcd_dvd_right _ _))).trans_lt fit
    exact output exit L (low.symm ▸ Nat.gcd_pos_of_pos_left _ hD) size top r
  | succ i ih =>
    let y := D.val^i*z
    have he : x=D.val*y := by rw [eq,pow_succ',mul_assoc]
    have yx : x/D.val=y := by rw [he,Nat.mul_div_cancel_left _ hD]
    have hy : 0 < y := by unfold y;positivity
    have fy : D.val*t*y < (2^K)^N := by
      rw [mul_comm _ t,mul_assoc,← he]
      exact fit
    have dy : D.val*t < (2^K)^N := (Nat.le_mul_of_pos_right _ hy).trans_lt fy
    have top : x/D.val < (2^K)^N := by
      rw [yx]
      exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos hD hp)).trans_lt fy
    rw [pow_succ,mul_assoc (D.val^i) D.val t] at r
    have next := ih (mode := .next) (by decide) (x := y) rfl (Nat.mul_pos hD hp) fy r
    rw [again exit last (show D.val ∣ x from ⟨y,he⟩),Nat.succ_mul,add_comm, timed_add]
    have step := next_cycle e d hD dy top n X
    rw [yx] at step
    exact around exit L (sheet_length ..) step next

theorem execute (hD : 0 < D.val) (ho : Odd n) (hn : 1 < n) (fit : n < (2^K)^N)
    (eq : n-1 = D.val^i*z) (hz : ¬ D.val ∣ z) (low : m.val = Nat.gcd D.val z)
    (r : Runs L (exit m) u
      (stack (candidate e d N n X z (m.val*D.val^i) m) a) b tree) :
    Runs (table e d exit L) (loc exit (.enter false (start D))) u
      (stack (Frame.ready e d N n X) a) b (timed (bill K N i) tree) := by
  have next := loop exit L (mode := .first) hD (by decide) eq (show 0 < 1 by decide)
    (by rw [one_mul];omega : 1*(n-1)<(2^K)^N) hz low (by simpa only [mul_one] using r)
  rw [bill,show i+2=(i+1)+1 by omega,Nat.add_mul,one_mul,add_comm,timed_add]
  exact around exit L (sheet_length ..) (first_cycle e d hD ho hn fit X) next

end BitRace.Frame.Factor

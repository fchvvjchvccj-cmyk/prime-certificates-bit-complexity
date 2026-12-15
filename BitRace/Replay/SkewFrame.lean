import BitRace.Replay.SkewProbe
import BitRace.Replay.HalfFrame

/-! 以偶数 j 取整块 q^(3j)，第四轨只乘 q^(2j)。沿用原末块电路和比较器。 -/

namespace BitRace.Frame.Factor.Half.Skewed
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Marked.MontGuard

variable {K N n X q j k v : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type}

def front (k j : ℕ) := k%(3*j)/2+2*j*(k/(3*j))
def tail (k j : ℕ) := k%(3*j)/2+j*(k/(3*j))
def block (K q : ℕ) := 2*span K (q^6)

theorem split_exp (k j : ℕ) (even : Even j) (hj : 0 < j) :
    k%2=(k%(3*j))%2 ∧ front k j + tail k j + k%2=k ∧
    tail k j ≤ front k j ∧ front k j ≤ 2*tail k j ∧ k/2 ≤ front k j ∧
    2*k ≤ 3*front k j + 3*j+2 := by
  have h := Nat.mod_add_div k (3*j)
  have par : k%2=(k%(3*j))%2 := by
    obtain ⟨x,hx⟩ := even
    have g : 3*j*(k/(3*j))=2*(3*x*(k/(3*j))) := by rw [hx];ring
    omega
  have lt := Nat.mod_lt k (show 0<3*j by omega)
  unfold front tail
  rw [mul_assoc] at h
  rw [mul_assoc 2 j]
  refine ⟨par,by omega,by omega,by omega,by omega,?_⟩
  omega

def base (K q j : ℕ) := digit K (q^(3*j))
def gain (K q j : ℕ) := digit K (q^(2*j))

def finishFrame (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N n X q j k v : ℕ) :=
  sheet e d N (q^(k%(3*j))*v) (q^(k%2)*v) n (q^(front k j)) 0 X

variable (exit : S) (L : S → Cmd S) {u a b : Bits} {tree : Tree}

theorem factor (hq : q.Prime) (even : Even j) (hj : 0 < j) (room : q^(3*j) < 2^K)
    (ho : Odd n) (hn : 1 < n) (fit : n < (2^K)^N)
    (eq : n-1=q^k*v) (nv : ¬ q ∣ v)
    (r : Runs L exit u (stack (finishFrame e d N n X q j k v) a) b tree) :
    Runs (code e d q (base K q j) (gain K q j) exit L)
      (wire q (base K q j) (gain K q j) exit (.enter false (start (base K q j)))) u
      (stack (Frame.ready e d N n X) a) b (timed (bill K N (k/(3*j))) tree) := by
  let l := k%(3*j)
  let m := digit K (q^(l/2))
  have pv := Nat.pos_of_ne_zero (show v ≠ 0 by intro e;exact nv (e.symm ▸ dvd_zero q))
  have pos := hq.pos
  have full : (base K q j).val=q^(3*j) := Nat.mod_eq_of_lt room
  have lt : q^(2*j) ≤ q^(3*j) := Nat.pow_le_pow_right pos (by omega)
  have mid : (gain K q j).val=q^(2*j) := Nat.mod_eq_of_lt (lt.trans_lt room)
  have le : l < 3*j := Nat.mod_lt _ (by omega)
  have sm : m.val=q^(l/2) :=
    Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right hq.one_lt (by omega : l/2 < 3*j)).trans room)
  obtain ⟨g,miss⟩ := part hq nv le
  have parity := (split_exp k j even hj).1
  have parts : m.val * (gain K q j).val^(k/(3*j))=q^(front k j) := by
    rw [sm,mid,← pow_mul,← pow_add];rfl
  have quo : q^l*v/m.val^2=q^(k%2)*v := by
    have h : q^l = (q^(l/2))^2*q^(k%2) := by
      rw [← pow_mul,← pow_add,parity]
      congr 1
      change l=l/2*2+l%2
      omega
    rw [sm,h,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
  apply execute exit L (m := m) (z := q^l*v) (by rw [full];positivity)
    (by rw [mid];positivity) (by rwa [mid,full]) ho hn fit
  · rw [eq,full,← mul_assoc,mul_comm _ (q^l),← pow_mul,← pow_add,Nat.mod_add_div]
  · rwa [full]
  · rw [full,g,Nat.log_pow hq.one_lt]
  · rw [sm];positivity
  · rw [sm,← pow_mul]
    exact (Nat.pow_lt_pow_right hq.one_lt (by omega : l/2*2<3*j)).trans room
  · rw [sm]
    exact (Nat.pow_le_pow_right hq.pos (by omega : l/2≤l)).trans (Nat.le_mul_of_pos_right _ pv)
  · rw [quo,parts]
    exact r


end BitRace.Frame.Factor.Half.Skewed

import BitRace.Replay.HalfLoop

/-! 精确提取指定素数的最大平方部分的平方根，不向机器传入重数。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}


theorem split_exp (k j : ℕ) :
    k/2=(k%(2*j))/2+j*(k/(2*j)) ∧ k%2=(k%(2*j))%2 := by
  have h := Nat.mod_add_div k (2*j)
  rw [mul_assoc] at h
  omega

def base (K q j : ℕ) := digit K (q^(2*j))
def gain (K q j : ℕ) := digit K (q^j)

def finishFrame (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N n X q j k v : ℕ) :=
  sheet e d N (q^(k%(2*j))*v) (q^(k%2)*v) n (q^(k/2)) 0 X

variable (exit : S) (L : S → Cmd S) {u a b : Bits} {tree : Tree}

theorem factor (hq : q.Prime) (hj : 0 < j) (room : q^(2*j) < 2^K)
    (ho : Odd n) (hn : 1 < n) (fit : n < (2^K)^N)
    (eq : n-1=q^k*v) (nv : ¬ q ∣ v)
    (r : Runs L exit u (stack (finishFrame e d N n X q j k v) a) b tree) :
    Runs (code e d q (base K q j) (gain K q j) exit L)
      (wire q (base K q j) (gain K q j) exit (.enter false (start (base K q j)))) u
      (stack (Frame.ready e d N n X) a) b (timed (bill K N (k/(2*j))) tree) := by
  let l := k%(2*j)
  let m := digit K (q^(l/2))
  have pv := Nat.pos_of_ne_zero (show v ≠ 0 by intro e;exact nv (e.symm ▸ dvd_zero q))
  have pos := hq.pos
  have full : (base K q j).val=q^(2*j) := Nat.mod_eq_of_lt room
  have lt : q^j ≤ q^(2*j) := Nat.pow_le_pow_right pos (by omega)
  have mid : (gain K q j).val=q^j := Nat.mod_eq_of_lt (lt.trans_lt room)
  have le : l < 2*j := Nat.mod_lt _ (by omega)
  have sm : m.val=q^(l/2) :=
    Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right hq.one_lt (by omega : l/2 < 2*j)).trans room)
  obtain ⟨g,miss⟩ := part hq nv le
  obtain ⟨half,parity⟩ := split_exp k j
  have parts : m.val * (gain K q j).val^(k/(2*j))=q^(k/2) := by
    rw [sm,mid,← pow_mul,← pow_add,← half]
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
    exact (Nat.pow_lt_pow_right hq.one_lt (by omega : l/2*2<2*j)).trans room
  · rw [sm]
    exact (Nat.pow_le_pow_right hq.pos (by omega : l/2≤l)).trans (Nat.le_mul_of_pos_right _ pv)
  · rw [quo,parts]
    exact r

open Marked.MontGuard

theorem window (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^64) :
    0 < span K (q^2) ∧ q^(2*span K (q^2)) < 2^K ∧ 2^16256 ≤ q^(2*span K (q^2)) := by
  rw [pow_mul]
  apply window_aux (c := 128) (by decide) hk (one_lt_pow₀ hq.one_lt (by decide))
  simpa only [← pow_mul] using (Nat.pow_le_pow_left small 2)

theorem paid (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^64)
    (eq : n-1=q^k*v) (hv : 0 < v) :
    512*(bill K (limbs n.size K) (k/(2*span K (q^2))) +
      Sweep.cost (wide K) (limbs n.size K) + 8) ≤ n.size^2 :=
  budget hk hb (layers hq (window hk hq small).2.2 eq hv)

end BitRace.Frame.Factor.Half

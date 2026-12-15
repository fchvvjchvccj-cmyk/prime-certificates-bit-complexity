import BitRace.Replay.FactorDiv

/-! 同一帧的正向行程。首轮从原数减一，整除后用新商覆盖旧商并扩大已证因子。
    非整除的最后一轮保留原商，只补足末块。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

def src (a : Task K) (x y n : ℕ) : ℕ :=
  match a.mode with
  | .first => n
  | .next => y
  | .last => x

def rate (a : Task K) : ℕ := if a.mode = .first then 0 else a.gain.val
def debit (a : Task K) (c : Digit K) : ℕ := if a.mode = .first then c.val else 0

def changeRow (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Rule (Reg K) (wide K) := fun st col =>
  let (r,u) := d.symm col
  let (x,y,n,t,_) := e.symm r
  let w := rate st.1*t.val+st.2.val
  let s := src st.1 x.val y.val n.val - debit st.1 st.2
  ((st.1,digit K (w/2^K)),d (e (digit K s,0,n,digit K w,false),u))

theorem sub (K z v : ℕ) (ok : v ≤ z%2^K) :
    digit K (z%2^K-v) = digit K (z-v) ∧ (z-v)/2^K=z/2^K := by
  have id : z-v=z%2^K-v+2^K*(z/2^K) := by have := Nat.mod_add_div z (2^K);omega
  rw [id,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by positivity : 0<2^K))),zero_add]
  exact ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm,rfl⟩

theorem src_map (a : Task K) (f : ℕ → ℕ) (x y n : ℕ) :
    src a (f x) (f y) (f n) = f (src a x y n) := by
  unfold src
  split <;> rfl

theorem carry_free (a : Task K) (c : Digit K) (t : ℕ) :
    debit a (digit K ((rate a*t+c.val)/2^K)) = 0 := by
  by_cases h : a.mode = .first
  · simp [rate,debit,h,digit,Nat.div_eq_of_lt c.isLt]
  · simp [debit,h]

theorem out_walk (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (a : Task K) (c : Digit K) (lo : debit a c ≤ src a x y n%2^K)
    (fit : rate a*t+c.val < (2^K)^N) (X : ℕ) :
    walk (changeRow e d) (a,c) (sheet e d N x y n t 0 X) =
      ((a,0),sheet e d N (src a x y n - debit a c) 0 n (rate a*t+c.val) 0 X) := by
  induction N generalizing x y n t X c with
  | zero =>
    rw [pow_zero] at fit
    have hc : c=0 := Fin.ext (by rw [Fin.val_zero];omega)
    subst c
    rfl
  | succ N ih =>
    let r := (rate a*(t%2^K)+c.val)/2^K
    have hs : rate a ≤ 2^K := by
      unfold rate
      split
      · omega
      · exact a.gain.isLt.le
    have hr : (digit K r).val = r := Nat.mod_eq_of_lt
      (shrink (Nat.mod_lt _ (by positivity)) c _ hs)
    obtain ⟨h1,h2⟩ := radix t (rate a) c.val K
    obtain ⟨h3,h4⟩ := sub K (src a x y n) (debit a c) lo
    have ht : rate a*(t/2^K)+(digit K r).val < (2^K)^N := by
      rw [hr,show rate a*(t/2^K)+r=(rate a*t+c.val)/2^K from h2.symm,
        Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
      exact fit
    have debit' : debit a (digit K r) = 0 := carry_free a c (t%2^K)
    have h := ih (x := x/2^K) (y := y/2^K) (n := n/2^K) (digit K r)
      (by rw [debit'];omega) ht (X/2^K)
    rw [debit',Nat.sub_zero,hr,src_map a (· / 2^K)] at h
    have low : src a (digit K x).val (digit K y).val (digit K n).val =
        src a x y n%2^K := src_map a (· % 2^K) x y n
    have first : changeRow e d (a,c) (d (e (lane K x y n t 0),digit K X)) =
        ((a,digit K r),d (e (lane K (src a x y n - debit a c) 0 n (rate a*t+c.val) 0),digit K X)) := by
      simp only [changeRow,lane,Equiv.symm_apply_apply,low,h3]
      change ((a,digit K r),d (e (digit K (src a x y n - debit a c),0,digit K n,
        digit K (rate a*(t%2^K)+c.val),false),digit K X)) = _
      rw [h1,show digit K 0=0 by exact Fin.ext (Nat.zero_mod _)]
      rfl
    simp only [sheet_cons,walk,first,Nat.zero_div,h,h4,h2]
    rfl

end BitRace.Frame.Factor

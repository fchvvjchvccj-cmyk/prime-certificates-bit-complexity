import BitRace.Replay.FactorAdvance

/-! 只用五条原有轨道。整除时保留试商，下次才提交。
    不整除时首轨仍为精确余因子，第二轨是不要的商。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

def runrule (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Bool → Rule (Reg K) (wide K)
  | false => changeRow e d
  | true => divrule e d

def done (m : Mode) (D : Digit K) (z : ℕ) : Reg K := (⟨m,D,D⟩,digit K (z%D.val))
def start (D : Digit K) : Reg K := (⟨.first,D,D⟩,digit K 1)
def repeatAt (D : Digit K) : Reg K := (⟨.next,D,D⟩,0)
def partialAt (D : Digit K) : Reg K := (⟨.last,D,D⟩,0)

def candidate (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N n X x t : ℕ) (D : Digit K) := sheet e d N x (x/D.val) n t 0 X

theorem cycle_eq (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (a : Task K) (c : Digit K) (ha : 0 < a.den.val) (lo : debit a c ≤ src a x y n%2^K)
    (fit : rate a*t+c.val < (2^K)^N) (top : src a x y n - debit a c < (2^K)^N) (X : ℕ) :
    both (runrule e d) (a,c) (sheet e d N x y n t 0 X) =
      ((a,digit K ((src a x y n - debit a c)%a.den.val)),
        candidate e d N n X (src a x y n - debit a c) (rate a*t+c.val) a.den) := by
  simp only [both,runrule,out_walk e d a c lo fit,div_walk e d a ha top,Sweep.flip_flip]
  rfl

theorem first_cycle (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    {D : Digit K} (hD : 0 < D.val) (ho : Odd n) (hn : 1 < n)
    (fit : n < (2^K)^N) (X : ℕ) :
    both (runrule e d) (start D) (Frame.ready e d N n X) =
      (done .first D (n-1),candidate e d N n X (n-1) 1 D) := by
  have hk : 0 < K := by
    by_contra! he
    rw [show K=0 by omega,pow_zero,one_pow] at fit
    omega
  have one : (digit K 1).val=1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk.ne')
  have lo : 1 ≤ n%2^K := by
    by_contra! lt
    exact ho.not_two_dvd_nat ((pow_dvd_pow 2 hk).trans
      (Nat.dvd_of_mod_eq_zero (show n%2^K=0 by omega)))
  let a : Task K := ⟨.first,D,D⟩
  have g : debit a (digit K 1) = 1 := one
  have m : rate a = 0 := rfl
  have s : src a 0 0 n = n := rfl
  have r := cycle_eq e d (N := N) (x := 0) (y := 0) (t := X) (n := n)
    a (digit K 1) hD (by rw [g,s];exact lo) (by rw [m,one];omega) (by rw [g,s];omega) X
  rw [g,s,m,one,zero_mul,zero_add] at r
  exact r

theorem next_cycle (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    {D : Digit K} (hD : 0 < D.val) (fit : D.val*t < (2^K)^N)
    (top : x/D.val < (2^K)^N) (n X : ℕ) :
    both (runrule e d) (repeatAt D) (candidate e d N n X x t D) =
      (done .next D (x/D.val),candidate e d N n X (x/D.val) (D.val*t) D) := by
  exact cycle_eq e d (N := N) (x := x) (y := x/D.val) (t := t) (n := n)
    ⟨.next,D,D⟩ 0 hD (Nat.zero_le _) fit top X

theorem last_cycle (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    {m : Digit K} (hm : 0 < m.val) (fit : m.val*t < (2^K)^N)
    (top : x < (2^K)^N) (D : Digit K) (n X : ℕ) :
    both (runrule e d) (partialAt m) (candidate e d N n X x t D) =
      (done .last m x,candidate e d N n X x (m.val*t) m) := by
  exact cycle_eq e d (N := N) (x := x) (y := x/D.val) (t := t) (n := n)
    ⟨.last,m,m⟩ 0 hm (Nat.zero_le _) fit top X

end BitRace.Frame.Factor

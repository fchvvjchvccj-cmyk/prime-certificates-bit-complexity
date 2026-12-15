import BitRace.CompletePrefix

/-! 从高位到低位试除一个固定块，保留被除数。商、余数都来自列中的真实位。
    首次试除不成功时仍能从同一帧继续处理。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

/-- 初始轮取 n−1，连续整除时改用上次试商，末轮从上次被除数提取剩余部分。 -/
inductive Mode where
  | first
  | next
  | last
  deriving DecidableEq

instance : Fintype Mode := ⟨{.first,.next,.last},by intro s; cases s <;> simp⟩

structure Task (K : ℕ) where
  mode : Mode
  den : Digit K
  gain : Digit K
  deriving Fintype

abbrev Reg (K : ℕ) := Task K × Digit K
abbrev Row (K : ℕ) := Column (wide K)

def divrule (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Rule (Reg K) (wide K) := fun st col =>
  let (r,u) := d.symm (revCol col)
  let (a,_,p,g,_) := e.symm r
  let w := a.val + 2^K*st.2.val
  let m := st.1.den.val
  ((st.1,digit K (w%m)),revCol (d (e (a,digit K (w/m),p,g,false),u)))

theorem pieces (K x m : ℕ) (hm : 0 < m) :
    let a := x%2^K+2^K*(x/2^K%m)
    a%m=x%m ∧ digit K (a/m)=digit K (x/m) ∧ x/m/2^K=x/2^K/m := by
  let a := x%2^K+2^K*(x/2^K%m)
  have id : x=a+m*(2^K*(x/2^K/m)) := by
    calc
      _ = x%2^K+2^K*(x/2^K) := (Nat.mod_add_div x _).symm
      _ = x%2^K+2^K*(x/2^K%m + m*(x/2^K/m)) := by rw [Nat.mod_add_div (x/2^K)]
      _ = _ := by unfold a;ring
  have quo : x/m=a/m+2^K*(x/2^K/m) :=
    (congrArg (· / m) id).trans (Nat.add_mul_div_left _ _ hm)
  have lt : a/m < 2^K := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have le : x/2^K%m+1 ≤ m := Nat.mod_lt _ hm
    have hi := Nat.mul_le_mul_left (2^K) le
    have lo := Nat.mod_lt x (by positivity : 0 < 2^K)
    rw [mul_add,mul_one] at hi
    unfold a
    omega
  refine ⟨((congrArg (· % m) id).trans (Nat.add_mul_mod_self_left _ m _)).symm,
    Fin.ext ?_,?_⟩
  · exact ((congrArg (· % 2^K) quo).trans (Nat.add_mul_mod_self_left _ _ _)).symm
  · rw [quo,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt lt,zero_add]

theorem end_walk {Q : Type} {m : ℕ} (g : Rule Q m) (q : Q) (cs : List (Column m)) (c : Column m) :
    walk g q (cs ++ [c]) =
      let a := walk g q cs
      let b := g a.1 c
      (b.1,a.2 ++ [b.2]) := by
  induction cs generalizing q with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,walk,ih]

theorem div_walk (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (a : Task K) (ha : 0 < a.den.val) (hx : x < (2^K)^N) (n t X : ℕ) :
    walk (divrule e d) (a,0) (Sweep.flip (sheet e d N x 0 n t 0 X)) =
      ((a,digit K (x%a.den.val)),Sweep.flip (sheet e d N x (x/a.den.val) n t 0 X)) := by
  induction N generalizing x n t X with
  | zero =>
    rw [pow_zero] at hx
    rw [show x=0 by omega,Nat.zero_mod]
    have hz : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
    rw [hz]
    rfl
  | succ N ih =>
    have top : x/2^K < (2^K)^N := by rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    have fs (c : Row K) (cs : List (Row K)) :
        Sweep.flip (c::cs) = Sweep.flip cs ++ [revCol c] := by simp [Sweep.flip]
    rw [sheet_cons,sheet_cons,fs,fs,end_walk,Nat.zero_div,Nat.zero_div,ih top]
    obtain ⟨lo,mid,hi⟩ := pieces K x a.den.val ha
    have rep : (digit K (x/2^K%a.den.val)).val = x/2^K%a.den.val :=
      Nat.mod_eq_of_lt ((Nat.mod_lt _ ha).trans a.den.isLt)
    simp only [divrule,rev_rev,Equiv.symm_apply_apply,lane,rep,hi]
    change ((a,digit K ((x%2^K+2^K*(x/2^K%a.den.val))%a.den.val)),
      _ ++ [revCol (d (e (digit K x,digit K ((x%2^K+2^K*(x/2^K%a.den.val))/a.den.val),
        digit K n,digit K t,false),digit K X))]) = _
    rw [lo,mid]
    rfl

end BitRace.Frame.Factor

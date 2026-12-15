import BitRace.Replay.HalfFactor

/-! 对实际余因子与平方根作无符号比较。低端先读，最后一个不同的块决定大小。
    若不满足判据，回程直接恢复原始交错帧。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}


def lt (v t : ℕ) (b : Bool) := decide (v<t ∨ v=t ∧ b=true)

theorem lt_digit (v t : ℕ) (b : Bool) {D : ℕ} (hp : 0 < D) :
    lt (v/D) (t/D) (lt (v%D) (t%D) b) = lt v t b := by
  have a := Nat.mod_add_div v D
  have c := Nat.mod_add_div t D
  have u := Nat.mod_lt v hp
  have w := Nat.mod_lt t hp
  apply Bool.eq_iff_iff.mpr
  simp only [lt,decide_eq_true_eq]
  rcases lt_trichotomy (v/D) (t/D) with h|h|h
  · have z := Nat.mul_le_mul_left D h
    rw [Nat.mul_succ] at z
    omega
  · rw [h] at a
    rw [h,lt_self_iff_false,false_or,and_iff_right rfl]
    have e : v%D=t%D ↔ v=t := by
      rw [← Nat.add_left_inj (n := D*(t/D)),a,c]
    have l : v%D<t%D ↔ v<t := by
      rw [← Nat.add_lt_add_iff_right (k := D*(t/D)),a,c]
    rw [e,l]
  · have z := Nat.mul_le_mul_left D h
    rw [Nat.mul_succ] at z
    omega

def cmp (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Watch.Observe Bool (wide K) := fun b col =>
  let (_,v,_,t,_) := e.symm (d.symm col).1
  lt v.val t.val b

theorem compare (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (x n X : ℕ) (b : Bool) (hv : v < (2^K)^N) (ht : t < (2^K)^N) :
    (sheet e d N x v n t 0 X).foldl (cmp e d) b = lt v t b := by
  induction N generalizing x v n t X b with
  | zero =>
    rw [pow_zero] at hv ht
    simp [sheet,attach,rows,digits,lt,show v=0 by omega,show t=0 by omega]
  | succ N ih =>
    have cut (w : ℕ) (hw : w < (2^K)^(N+1)) : w/2^K < (2^K)^N := by
      rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    rw [sheet_cons,List.foldl_cons,Nat.zero_div,ih _ _ _ _ (cut _ hv) (cut _ ht)]
    simp only [cmp,Equiv.symm_apply_apply,lane,digit]
    exact lt_digit v t b (by positivity)

def back (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Rule Bool (wide K) := fun keep col =>
  let (r,u) := d.symm (revCol col)
  let (_,_,n,_,_) := e.symm r
  (keep, if keep then col else revCol (d (e (0,0,n,u,false),u)))

theorem restored (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N x v n t X : ℕ) (keep : Bool) :
    walk (back e d) keep (Sweep.flip (sheet e d N x v n t 0 X)) =
      (keep, Sweep.flip (if keep then sheet e d N x v n t 0 X else Frame.ready e d N n X)) := by
  have fs (c : Row K) (cs : List (Row K)) :
      Sweep.flip (c::cs) = Sweep.flip cs ++ [revCol c] := by simp [Sweep.flip]
  unfold Frame.ready
  induction N generalizing x v n t X with
  | zero => cases keep <;> rfl
  | succ N ih =>
    rw [sheet_cons,fs,end_walk,Nat.zero_div,ih]
    cases keep
    · have z : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
      simp only [Bool.false_eq_true,↓reduceIte,sheet_cons,fs,Nat.zero_div,back,rev_rev,
        Equiv.symm_apply_apply,lane,z]
      rfl
    · simp only [↓reduceIte,back,fs]

def test (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Bool → Rule Bool (wide K)
  | false => Watch.plain (cmp e d)
  | true => back e d

def nextFrame (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (N x v n t X : ℕ) :=
  if v<t then sheet e d N x v n t 0 X else Frame.ready e d N n X

theorem step (go : Bool → S) {L : S → Cmd S} {a b u : Bits} {tree : Tree}
    (hv : v < (2^K)^N) (ht : t < (2^K)^N)
    (r : Runs L (go (decide (v<t))) u (stack (nextFrame e d N x v n t X) a) b tree) :
    Runs (Watch.table (test e d) go L) (.inl (.enter false false)) u
      (stack (sheet e d N x v n t 0 X) a) b (timed (Sweep.cost (wide K) N) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length e d N x v n t 0 X)]
  apply both_runs (Watch.connected (test e d) go L) (q := false)
  simp only [both,test,Watch.plain_walk,compare e d x n X false hv ht,restored,
    Sweep.flip_flip,lt,Bool.false_eq_true,and_false,or_false,decide_eq_true_eq]
  exact Watch.resume _ _ r

end BitRace.Frame.Factor.Half

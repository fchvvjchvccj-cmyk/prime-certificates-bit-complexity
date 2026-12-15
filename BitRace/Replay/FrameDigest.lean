import BitRace.Replay.FrameWatch

/-! 一个常模数的全部余数信息可在五轨帧上取得。固定的有限模数可任意选取。
    已经恢复原帧时收费一次往返，与原来的比较复位融合时不额外搬运。 -/

namespace BitRace.Frame.Watch

open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay
open Marked.MontGuard

abbrev Info (m : ℕ) := ZMod m × ZMod m

variable {K m N x y n t i X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} {S : Type} {L : S → Cmd S} {u a b : Bits} {tree : Tree}

def digitN (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (c : Column (wide K)) : Digit K := (e.symm (d.symm c).1).2.2.1

def readMod (m : ℕ) (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Observe (Info m) (wide K) :=
  fun v c => (v.1+v.2*(digitN e d c).val,v.2*(2^K : ℕ))

theorem read_fold (s r : ZMod m) (hn : n < (2^K)^N) :
    (sheet e d N x y n t i X).foldl (readMod m e d) (s,r) =
      (s+r*n,r*((2^K)^N : ℕ)) := by
  induction N generalizing x y n t i X s r with
  | zero =>
    have : n = 0 := by rw [pow_zero] at hn;omega
    simp [sheet,rows,digits,attach,this]
  | succ N ih =>
    have cut : n / 2^K < (2^K)^N := by rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    have low : readMod m e d (s,r) (d (e (lane K x y n t i),digit K X)) =
        (s+r*((n%2^K:ℕ):ZMod m),r*(2^K:ℕ)) := by simp [readMod,digitN,lane,digit]
    have part := congrArg (fun u : ℕ => (u:ZMod m)) (Nat.mod_add_div n (2^K))
    simp only [Nat.cast_add,Nat.cast_mul] at part
    rw [sheet_cons,List.foldl_cons,low,ih _ _ cut,pow_succ' (2^K) N]
    apply Prod.ext
    · dsimp only
      linear_combination r*part
    · dsimp only
      rw [Nat.cast_mul,mul_assoc]

def init (m : ℕ) : Info m := (0,1)

def exit (go : ℕ → S) (v : Info m) := go v.1.val

theorem extract (m : ℕ) (go : ℕ → S) (hn : n < (2^K)^N)
    (next : Runs L (go (n%m)) u (stack (ready e d N n X) a) b tree) :
    Runs (table (act (plain (readMod m e d))) (exit go) L) (.inl (.enter false (init m)))
      u (stack (ready e d N n X) a) b (timed (Sweep.cost (wide K) N) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length e d N 0 0 n X 0 X)]
  apply observe
  unfold ready init exit
  simp only [read_fold _ _ hn,one_mul,zero_add,ZMod.val_natCast]
  exact next

def branch (go : Bool → ℕ → S) (v : Bool × Info m) := go v.1 v.2.1.val

/-- 对原校验复位动作的有限状态扩展。输出帧和原比较布尔值均保持不变。 -/
theorem combined (m : ℕ) (go : Bool → ℕ → S)
    (hn : n < (2^K)^N) (ht : t < (2^K)^N) (hx : X < (2^K)^N)
    (next : Runs L (go (decide (t=X)) (n%m)) u (stack (ready e d N n X) a) b tree) :
    Runs (table (act (watch (restore e d) (readMod m e d))) (branch go) L)
      (.inl (.enter false (true,init m))) u (stack (sheet e d N 0 y n t 0 X) a) b
      (timed (Sweep.cost (wide K) N) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length e d N 0 y n t 0 X)]
  apply execute
  obtain ⟨out,same⟩ := restored e d true n y ht hx
  have flag : (walk (restore e d) true (sheet e d N 0 y n t 0 X)).1 = decide (t=X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [same,decide_eq_true_eq,eq_self,true_and]
  rw [watched]
  simp only [branch,init,flag,out,read_fold _ _ hn,one_mul,zero_add,ZMod.val_natCast]
  exact next

theorem price : Sweep.cost (wide K) N = (20*K+8)*N+4 := by
  unfold Sweep.cost wide
  ring

theorem linear {b : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    Sweep.cost (wide K) (limbs b K) ≤ 26*b := by
  obtain ⟨lo,_,hi⟩ := layout hk hb
  rw [price]
  have := Nat.mul_le_mul_right (limbs b K) hk
  nlinarith only [lo,hi,this]

theorem fixed [NeZero m] [Fintype S] :
    Nonempty (Fintype (Sweep.PC (Info m) (wide K) ⊕ S)) ∧
    Nonempty (Fintype (Sweep.PC (Bool × Info m) (wide K) ⊕ S)) :=
  ⟨⟨inferInstance⟩,⟨inferInstance⟩⟩

end BitRace.Frame.Watch

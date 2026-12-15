import tools.e3.BlockDigit

/-! 由低到高读取 n 的交错列。常数乘加只更新有限控制，保留所有输入位。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open BitRace.Frame.Watch BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit
variable {K N y X i : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def read (k : ℕ) (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) :
    Observe (ObserveState k) (wide K) :=
  fun q c => next k K q (digitN e d c)

theorem fold (q : ObserveState k) (hn : n < (2^K)^N) :
    finish ((sheet e d N x y n t i X).foldl (read k e d) q) =
      q.2 (color (k*n+q.1.val)) := by
  induction N generalizing x y n t i X q with
  | zero =>
    have : n=0 := by rw [pow_zero] at hn;omega
    simp [sheet,rows,Mont.digits,attach,this,finish]
  | succ N ih =>
    have cut : n / 2^K < (2^K)^N := by rwa [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ]
    have low : read k e d q (d (e (lane K x y n t i),digit K X)) =
        next k K q (digit K n) := by simp [read,digitN,lane]
    rw [sheet_cons,List.foldl_cons,low,ih _ cut]
    let z := k*(n%2^K)+q.1.val
    change q.2 (combine (color (z%2^K)) (color (k*(n/2^K)+z/2^K))) = _
    rw [← split_color (Nat.mod_lt z (show 0 < (2:ℕ)^K by positivity))]
    apply congrArg q.2
    apply congrArg color
    have part := Nat.mod_add_div n (2^K)
    calc
      _ = z%2^K+2^K*(z/2^K)+k*(2^K*(n/2^K)) := by ring
      _ = k*(n%2^K+2^K*(n/2^K))+q.1.val := by rw [Nat.mod_add_div];unfold z;ring
      _ = _ := by rw [part]

theorem check (hk : 0 < k) (hn : n < (2^K)^N) :
    finish ((sheet e d N x y n t i X).foldl (read k e d) (initial k)) =
      color (k*n+1) := by
  rw [fold _ hn]
  simp [initial,Nat.mod_eq_of_lt (by omega : 1 < k+1)]

def exitOn (go : Bool → S) (q : ObserveState k) := go (finish q).2

theorem run (hk : 0 < k) (go : Bool → S) (hn : n < (2^K)^N)
    (cont : Runs L (go (color (k*n+1)).2) u (stack (Frame.ready e d N n X) a) v tree) :
    Runs (table (act (plain (read k e d))) (exitOn go) L) (.inl (.enter false (initial k)))
      u (stack (Frame.ready e d N n X) a) v (timed (Sweep.cost (wide K) N) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length e d N 0 0 n X 0 X)]
  apply observe
  unfold Frame.ready exitOn
  rw [check hk hn]
  exact cont

/-- 与低阶筛的恢复列共用一次往返。后继可同时看到旧比较和新增命中位。 -/
theorem fused (hk : 0 < k) (go : Bool → Bool → S)
    (hn : n < (2^K)^N) (ht : t < (2^K)^N) (hx : X < (2^K)^N)
    (cont : Runs L (go (decide (t=X)) (color (k*n+1)).2) u
      (stack (Frame.ready e d N n X) a) v tree) :
    Runs (table (act (watch (restore e d) (read k e d)))
      (fun q => go q.1 (finish q.2).2) L)
      (.inl (.enter false (true,initial k))) u (stack (sheet e d N 0 y n t 0 X) a) v
      (timed (Sweep.cost (wide K) N) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length e d N 0 y n t 0 X)]
  apply Frame.Watch.execute
  obtain ⟨out,same⟩ := restored e d true n y ht hx
  have flag : (walk (restore e d) true (sheet e d N 0 y n t 0 X)).1 = decide (t=X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [same,decide_eq_true_eq,eq_self,true_and]
  rw [Frame.Watch.watched]
  simp only [flag,out,check hk hn]
  exact cont

end BitRace.Replay.Composite.Early

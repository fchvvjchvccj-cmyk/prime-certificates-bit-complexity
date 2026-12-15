import tools.e3.BlockSelect

/-! 第一列选路并同时执行第一次乘加。后续只持有一条选中的进位链。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open BitRace.Frame.Watch BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit
variable {N y X i : ℕ} {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Tracker := Option ((j : Index) × ObserveState (coef j))

def track (e : Lane 16384 ≃ Column (MulDigit.width 16384)) (d : Mont.Ext 16384) :
    Observe Tracker (wide 16384) :=
  fun q c =>
    match q with
    | none =>
      let j := first (digitN e d c)
      some ⟨j, read (coef j) e d (initial (coef j)) c⟩
    | some ⟨j,s⟩ => some ⟨j,read (coef j) e d s c⟩

def answer : Tracker → Bool
  | none => false
  | some ⟨_,s⟩ => (finish s).2

theorem follow (j : Index) (s : ObserveState (coef j)) (cs : List (Column (wide 16384))) :
    cs.foldl (track e d) (some ⟨j,s⟩) = some ⟨j,cs.foldl (read (coef j) e d) s⟩ := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih (read (coef j) e d s c)

set_option exponentiation.threshold 16384 in
theorem result (pn : 1 < n) (hn : n < (2^16384)^N) :
    answer ((sheet e d N x y n t i X).foldl (track e d) none) = auto n := by
  cases N with
  | zero => rw [pow_zero] at hn;omega
  | succ N =>
    let j := first (digit 16384 n)
    have eq := check (e:=e) (d:=d) (x:=x) (y:=y) (t:=t) (i:=i) (X:=X) (coef_bound j).1 hn
    rw [sheet_cons,List.foldl_cons] at eq ⊢
    have sel : first (digitN e d (d (e (lane 16384 x y n t i), digit 16384 X))) = j :=
      by simp [digitN,lane,j]
    let c := d (e (lane 16384 x y n t i), digit 16384 X)
    have start : track e d none c =
        some ⟨j, read (coef j) e d (initial (coef j)) c⟩ := by
      change (some ⟨first (digitN e d c), read (coef (first (digitN e d c))) e d (initial (coef (first (digitN e d c)))) c⟩ : Tracker) = _
      change first (digitN e d c) = j at sel
      rw [sel]
    rw [start,follow]
    exact congrArg Prod.snd eq

theorem run_auto (go : Bool → S) (pn : 1 < n) (hn : n < (2^16384)^N)
    (cont : Runs L (go (auto n)) u (stack (Frame.ready e d N n X) a) v tree) :
    Runs (table (act (plain (track e d))) (fun q => go (answer q)) L)
      (.inl (.enter false none)) u (stack (Frame.ready e d N n X) a) v
      (timed (Sweep.cost (wide 16384) N) tree) := by
  rw [← congrArg (Sweep.cost (wide 16384)) (sheet_length e d N 0 0 n X 0 X)]
  apply observe
  unfold Frame.ready
  rw [result pn hn]
  exact cont

theorem fuse_auto (go : Bool → Bool → S) (pn : 1 < n) (hn : n < (2^16384)^N)
    (ht : t < (2^16384)^N) (hx : X < (2^16384)^N)
    (cont : Runs L (go (decide (t=X)) (auto n)) u (stack (Frame.ready e d N n X) a) v tree) :
    Runs (table (act (watch (restore e d) (track e d)))
      (fun q => go q.1 (answer q.2)) L)
      (.inl (.enter false (true,none))) u (stack (sheet e d N 0 y n t 0 X) a) v
      (timed (Sweep.cost (wide 16384) N) tree) := by
  rw [← congrArg (Sweep.cost (wide 16384)) (sheet_length e d N 0 y n t 0 X)]
  apply Frame.Watch.execute
  obtain ⟨out,same⟩ := restored e d true n y ht hx
  have flag : (walk (restore e d) true (sheet e d N 0 y n t 0 X)).1 = decide (t=X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [same,decide_eq_true_eq,eq_self,true_and]
  rw [Frame.Watch.watched]
  simp only [flag,out,result pn hn]
  exact cont

end BitRace.Replay.Composite.Early

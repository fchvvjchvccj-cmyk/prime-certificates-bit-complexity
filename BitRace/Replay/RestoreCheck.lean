import BitRace.Replay.MontGuard

/-! One actual roundtrip compares all K-bit digits and simultaneously
restores the resident input for the continuation. -/
namespace BitRace.Marked.MontGuard
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont Replay

variable {K N y n t x : ℕ}

def restore (e : Lane K ≃ Column (width K)) (d : Ext K) : Rule Bool (wide K) :=
  fun same col =>
    let (l,x) := d.symm col
    let (_,_,n,t,_) := e.symm l
    (same && decide (t=x),d (e (0,0,n,x,false),x))

private theorem eq_parts (r t x : ℕ) : t = x ↔ t%r = x%r ∧ t/r = x/r := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨low,high⟩
    exact (Nat.div_add_mod t r).symm.trans (by rw [high,low,Nat.div_add_mod])

theorem restored (e : Lane K ≃ Column (width K)) (d : Ext K) (v : Bool)
    (n y : ℕ) (ht : t < (2^K)^N) (hx : x < (2^K)^N) :
    let g := walk (restore e d) v (sheet e d N 0 y n t 0 x)
    g.2 = sheet e d N 0 0 n x 0 x ∧ (g.1 = true ↔ v = true ∧ t=x) := by
  induction N generalizing n t x y v with
  | zero =>
    simp only [pow_zero] at ht hx
    have ts : t = 0 := by omega
    have xs : x = 0 := by omega
    simp [sheet,rows,attach,digits,walk,ts,xs]
  | succ N ih =>
    have cut (u : ℕ) (h : u < (2^K)^(N+1)) : u / 2^K < (2^K)^N := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ]
      exact h
    let w := v && decide (t%2^K=x%2^K)
    have step : restore e d v (d (e (lane K 0 y n t 0), digit K x)) =
        (w,d (e (lane K 0 0 n x 0),digit K x)) := by
      have h₀ : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
      have eq : (digit K t = digit K x) ↔ t%2^K = x%2^K := Fin.ext_iff
      simp [restore,w,lane,h₀,eq]
    obtain ⟨sheet',same⟩ := ih w (n/2^K) (y/2^K) (cut t ht) (cut x hx)
    simp only [sheet_cons,walk,step,Nat.zero_div,sheet',true_and,same]
    rw [eq_parts (2^K) t x]
    simp only [w,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

variable {S : Type} {P : S → Cmd S} {e : Lane K ≃ Column (width K)}
  {d : Ext K} {u a b : Bits} {ι : Setup K → S} {tree : Tree}

theorem compare_run (h : Connected P (act (restore e d)) ι)
    (ht : t < (2^K)^N) (hx : x < (2^K)^N)
    (r : Runs P (ι (.done (decide (t=x)))) u
      (stack (sheet e d N 0 0 n x 0 x) a) b tree) :
    Runs P (ι (launch K)) u (stack (sheet e d N 0 y n t 0 x) a) b
      (timed (cost (wide K) N) tree) := by
  rw [← congrArg (cost (wide K)) (sheet_length e d N 0 y n t 0 x)]
  unfold launch
  apply both_runs h
  simp only [both,walk_back,Sweep.flip_flip]
  obtain ⟨reset,eq⟩ := restored e d true n y ht hx
  have flag : (walk (restore e d) true (sheet e d N 0 y n t 0 x)).1 = decide (t=x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [eq,decide_eq_true_eq,eq_self,true_and]
  change Runs P (ι (.done (walk (restore e d) true (sheet e d N 0 y n t 0 x)).1)) u
    (stack (walk (restore e d) true (sheet e d N 0 y n t 0 x)).2 a) b tree
  rwa [reset,flag]

end BitRace.Marked.MontGuard

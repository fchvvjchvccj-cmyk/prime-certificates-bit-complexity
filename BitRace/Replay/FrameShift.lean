import BitRace.Replay.FrameReader

/-! Append a high-to-low chunk to the resident raw word on a reversed
sheet. The first half of the roundtrip exposes the low digit. The second
half shifts both copies of the word and leaves the modulus untouched. -/
namespace BitRace.Frame
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N : ℕ}

def ready (e : Lane K ≃ Column (width K)) (d : Ext K) (N n x : ℕ) :=
  sheet e d N 0 0 n x 0 x

def shift (e : Lane K ≃ Column (width K)) (d : Ext K) (s : ℕ) :
    Rule (Digit K) (wide K) := fun c col =>
  let (r,b) := d.symm col
  let (_,_,n,_,_) := e.symm r
  let a := s*b.val+c.val
  let x := digit K a
  (digit K (a/2^K), d (e (0,0,n,x,false),x))

def feed (e : Lane K ≃ Column (width K)) (d : Ext K) (s : ℕ) :
    Bool → Rule (Digit K) (wide K)
  | false => act (shift e d s) true
  | true => shift e d s

theorem radix (x s c : ℕ) (K : ℕ) :
    digit K (s*(x%2^K)+c) = digit K (s*x+c) ∧
      (s*x+c)/2^K = s*(x/2^K) + (s*(x%2^K)+c)/2^K := by
  have he : s*x+c = s*(x%2^K)+c + 2^K*(s*(x/2^K)) := by
    calc
      _ = s*(x%2^K + 2^K*(x/2^K))+c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [he, Nat.add_mul_div_left _ _ (by positivity), add_comm (_ / _)]
  exact ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm,rfl⟩

theorem shift_walk (e : Lane K ≃ Column (width K)) (d : Ext K) {s : ℕ} (hs : s ≤ 2^K)
    (c : Digit K) (N n x : ℕ) :
    (walk (shift e d s) c (ready e d N n x)).2 = ready e d N n (s*x+c.val) := by
  induction N generalizing x n c with
  | zero => rfl
  | succ N ih =>
    let r := (s*(x%2^K)+c.val)/2^K
    have lo : (digit K r).val = r := Nat.mod_eq_of_lt (shrink (Nat.mod_lt _ (by positivity)) c s hs)
    obtain ⟨head,tail⟩ := radix x s c.val K
    have h₀ : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
    have step : shift e d s c (d (e (lane K 0 0 n x 0), digit K x)) =
        (digit K r,d (e (lane K 0 0 n (s*x+c.val) 0),digit K (s*x+c.val))) := by
      simp only [shift,lane,Equiv.symm_apply_apply]
      change (digit K r,d (e (0,0,digit K n,digit K (s*(x%2^K)+c.val),false),
        digit K (s*(x%2^K)+c.val))) = _
      rw [head,h₀]
      rfl
    have h := ih (digit K r) (n/2^K) (x/2^K)
    rw [lo] at h
    unfold ready at *
    simp only [sheet_cons, walk, step, Nat.zero_div, h, tail]
    rfl

theorem update (e : Lane K ≃ Column (width K)) (d : Ext K) {s : ℕ} (hs : s ≤ 2^K)
    (c : Digit K) (N n x : ℕ) :
    (both (feed e d s) c (Sweep.flip (ready e d N n x))).2 = Sweep.flip (ready e d N n (s*x+c.val)) := by
  simp only [both,feed,walk_back,Sweep.flip_flip,shift_walk e d hs]

variable {S : Type} {e : Lane K ≃ Column (width K)} {d : Ext K}
    {P : S → Cmd S} {u a b : Bits} {tree : Tree}

theorem shift_run {s n x : ℕ} {ι : PC (Digit K) (wide K) → S} {exit : S}
    (h : Connected P (feed e d s) ι) (next : ∀ q, ι (.done q) = exit)
    (hs : s ≤ 2^K) (c : Digit K)
    (r : Runs P exit u (stack (Sweep.flip (ready e d N n (s*x+c.val))) a) b tree) :
    Runs P (ι (.enter false c)) u (stack (Sweep.flip (ready e d N n x)) a) b
      (timed (cost (wide K) N) tree) := by
  have len : (Sweep.flip (ready e d N n x)).length = N := by rw [flip_length,ready,sheet_length]
  rw [← congrArg (cost (wide K)) len]
  apply both_runs h
  rwa [next,update e d hs]

end BitRace.Frame

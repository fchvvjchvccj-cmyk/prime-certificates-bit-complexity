import BitRace.Replay.StretchMixWord

/-! Linear-time word stream for a complete K-step update. The output
has the same length as the input: suppress the first column and flush
the final carry. The growing matrix is not stored on the stacks. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def flush (B : ℤ) (m : Map2) : Duo → List Duo → List Duo
  | c, [] => [lowPair B c]
  | c, x::xs =>
    let t := total m c x
    lowPair B t :: flush B m (highPair B t) xs

variable {K J : ℕ} {B : ℤ} {m : Map2} {a c b : Duo}

theorem charge_digits (B : ℤ) (j : ℕ) (x : Duo) : (digits B j x).length=j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [digits,List.length_cons,ih]

theorem flush_eq (hb : 4≤B) (sz : padded B J a) (m : Map2) (c : Duo) :
    flush B m c (digits B J a) = digits B (J+1) (total m c a) := by
  induction J generalizing a c with
  | zero =>
    have h : total m c a=c := by rw [no_room sz];simp [total,zero,dot]
    rw [h];rfl
  | succ j ih =>
    rw [digits,flush,digits,live_low m c a B,live_up (by omega : 0<B) m c a]
    exact congrArg (List.cons _) (ih (drop hb sz) _)

theorem flush_jump (hk : 8≤K) (sz : padded (2^K) J a) (ho : odd a) :
    flush (2^K) (chooseMatrix K (advice K J a)) zero (digits (2^K) J a) =
      zero :: digits (2^K) J (jump K J a) := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  have hp : 0<(2:ℤ)^K := by positivity
  have hm : total (matrix K J a) zero a=scaled (2^K) (jump K J a) := by
    have eq : total (matrix K J a) zero a=app (matrix K J a) a := by
      simp only [total,zero,zero_add,app]
    rw [eq]
    exact (jump_good hk sz ho).value
  rw [truthful hk sz,flush_eq hb sz,hm,digits,zero_digit hp,raise hp]

end BitRace.PowerClass.Stretch.Sparse.Descend

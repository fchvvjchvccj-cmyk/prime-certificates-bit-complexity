import BitRace.Replay.StretchDeck

/-! A delayed sweep performs the batched integer matrix step.
A pending side column follows the emitted, not the consumed, digit. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel Slide

abbrev Carry (K : ℕ) := Pair (2^K) × Option (Header K)

variable {K J : ℕ} {a c : Duo}

def putLater (e : Wire K) (d : Duo) (h : Option (Header K)) :=
  h.map fun v => e (label K d v)

def mill (e : Wire K) (i : Info K) : Rule (Carry K) (5*K+1) where
  step q b :=
    let d := e.symm b
    let t := total (chooseMatrix K i) (readPair q.1) (extract d)
    ((hold _ (highPair (2^K) t),some (readHead d)),putLater e (lowPair (2^K) t) q.2)
  final q := putLater e (lowPair (2^K) (readPair q.1)) q.2

def stitch (e : Wire K) (h : Option (Header K)) (n p : ℕ) :
    List Duo → List (Column (5*K+1))
  | [] => []
  | d::ds => (putLater e d h).toList ++ deck e ds n p

theorem with_head (e : Wire K) (ds : List Duo) (n p : ℕ) :
    stitch e (some (stamp K n p)) (n/2^K) (p/2) ds = deck e ds n p := by
  cases ds <;> rfl

theorem delayed (e : Wire K) (i : Info K) (hk : 8≤K)
    (hc : height c≤2^K) (h : Option (Header K)) (n p : ℕ) (a : Duo) (J : ℕ) :
    (flow (mill e i) (hold _ c,h) (bed e J a n p)).2 =
      stitch e h n p (flush (2^K) (chooseMatrix K i) c (digits (2^K) J a)) := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  have hm : bounded (chooseMatrix K i) (2^K) := plan_bound _ _ _
  induction J generalizing n p h c a with
  | zero =>
    have hs : height c≤((2^K:ℕ):ℤ) := by push_cast;exact hc
    simp only [bed,digits,deck,flow,mill,held hs,stitch,flush,List.append_nil]
  | succ J ih =>
    have hs : height c≤((2^K:ℕ):ℤ) := by push_cast;exact hc
    let t := total (chooseMatrix K i) c (lowPair (2^K) a)
    have ht : height (highPair (2^K) t) ≤ 2^K := step_bound hb hm hc a
    have eq := ih ht (some (stamp K n p)) (n/2^K) (p/2) (highPair (2^K) a)
    rw [with_head] at eq
    simp only [bed,digits,deck,flow,flush,stitch]
    change _ ++ _ = _
    simp only [mill,Equiv.symm_apply_apply,held hs,read_label]
    exact congrArg (fun ds => (putLater e (lowPair (2^K) t) h).toList ++ ds) eq

def beginMill (K : ℕ) : Carry K := (hold _ zero,none)

theorem milled (e : Wire K) (hk : 8≤K) (sz : padded (2^K) J a) (ho : odd a) (n p : ℕ) :
    (flow (mill e (advice K J a)) (beginMill K) (bed e J a n p)).2 =
      bed e J (jump K J a) n p := by
  have h : height zero ≤ (2:ℤ)^K := by simp [height,zero]
  rw [beginMill,delayed e _ hk h,flush_jump hk sz ho]
  rfl

end BitRace.PowerClass.Stretch.Sparse.Descend

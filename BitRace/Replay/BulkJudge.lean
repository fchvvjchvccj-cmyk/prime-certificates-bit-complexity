import BitRace.Replay.BulkState

/-! The final observation preserves the whole physical sheet.
One accept bit means all comparisons succeeded. -/
namespace BitRace.PowerClass.Parallel
open EF.Criterion EF.Criterion.Sweep Shift.Cyclic Degree.Projective Replay
variable {K h N L n y : ℕ} {x : Vector h} {cs : Sheet h K} {S : Type}
  (e : Code h K) (s : Cell K ≃ Column (span K)) (d : MulDigit.Lane K ≃ Column (MulDigit.width K))
  {a b u : Bits} {tree : Tree}

abbrev Verdict (h K : ℕ) := ZMod h → Cancel.Compare K

def initialTest (h K : ℕ) (_ : ZMod h) := Cancel.beginTest K
noncomputable def watch (q : Verdict h K) (c : Column (width h K)) (j : ZMod h) :=
  Cancel.observe s (q j) (view e s j c)

theorem viewed (rows : Sheet h K) (q : Verdict h K) (j : ZMod h) :
    rows.foldl (watch e s) q j =
      (rows.map (view e s j)).foldl (Cancel.observe s) (q j) := by
  induction rows generalizing q with
  | nil => rfl
  | cons c rows ih => rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons];rfl

def rest (K n y L : ℕ) (x : Vector h) : Vector h :=
  fun i => Cancel.value K n y (x i) L

theorem atRest (ok : View e s cs N x y n (2^(N-L)))
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N) (limit : L≤N) :
    View e s (path e s d cs L) N (rest K n y L x) y n 0 := by
  intro j
  rw [simulation e s d ok odd xs space ns limit le_rfl j,Cancel.final _ _ _ _ _ _ limit]
  rfl

variable [NeZero h]

def good (q : Verdict h K) := decide (∀ j, Cancel.flag (q j)=true)
def agree (n : ℕ) (x : Vector h) (y : ℕ) := decide (∀ j, x j%n=y%n)

theorem verdict (hk : 0<K) (ok : View e s cs N (rest K n y L x) y n 0)
    (odd : Odd n) (xs : ∀ k, x k < (2^K)^N) (space : y+n ≤ (2^K)^N)
    (ns : n < (2^K)^N)
    (left : ∀ j, x j < y+(2^K)^L*n) (right : ∀ j, y < x j+(2^K)^L*n) :
    good (cs.foldl (watch e s) (initialTest h K))=agree n x y := by
  have ys : y < (2^K)^N := by have := odd.pos;omega
  apply Bool.eq_iff_iff.mpr
  rw [good,agree,decide_eq_true_eq,decide_eq_true_eq]
  apply forall_congr'
  intro j
  rw [viewed,ok]
  exact (Cancel.finish s hk (Cancel.fits odd (xs j) space L) ys ns).trans
    (Cancel.criterion odd K L (left j) (right j)).symm

end BitRace.PowerClass.Parallel

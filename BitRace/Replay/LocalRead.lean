import BitRace.Replay.LocalLow

/-! Read (x,y,n) in little-endian columns. The mark selects
the low column only. The observer leaves the three tracks intact. -/
namespace BitRace.PowerClass.Shift.Packed.LocalTest
open EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit Cyclic
variable {K N x y n : ℕ}

structure Carry (K : ℕ) where
  digit : Digit K
  l : Digit K
  r : Digit K
  same : Bool
  deriving Fintype

def start (K : ℕ) : Carry K := ⟨0,0,0,true⟩

def val (A c : Digit K) (x n : ℕ) := c.val+x+A.val*n

def compare (A c x n : Digit K) := val A c x.val n.val

def up (A c x n : Digit K) := MulDigit.digit K (compare A c x n/2^K)

noncomputable def see (A : Digit K) (q : Carry K) (col : Cell K) : Carry K :=
  let (x,y,n,m) := col
  let f := if m then first A x y n else q.digit
  ⟨f,up A q.l x n,up f q.r y n,
    q.same && decide (compare A q.l x n % 2^K = compare f q.r y n % 2^K)⟩

def need (A : Digit K) (q : Carry K) (x y n : ℕ) :=
  q.same=true ∧ val A q.l x n=val q.digit q.r y n

def done' (q : Carry K) := q.same && decide (q.l=q.r)

theorem line (A c : Digit K) (x n : ℕ) :
    val A c x n % 2^K = compare A c (digit K x) (digit K n) % 2^K ∧
    val A c x n / 2^K =
      val A (up A c (digit K x) (digit K n)) (x/2^K) (n/2^K) :=
  sum_step (⟨.body,A,c,0,0,0,false,true⟩ : Reg K) n x

theorem one (A : Digit K) (q : Carry K) (x y n m : ℕ) :
    let f := if m%2=1 then first A (digit K x) (digit K y) (digit K n) else q.digit
    need A (see A q (cell K x y n m)) (x/2^K) (y/2^K) (n/2^K) ↔
      q.same=true ∧ val A q.l x n=val f q.r y n := by
  let f := if m%2=1 then first A (digit K x) (digit K y) (digit K n) else q.digit
  obtain ⟨a,c⟩ := line A q.l x n
  obtain ⟨b,d⟩ := line f q.r y n
  simp only [need,see,cell,decide_eq_true_eq,Bool.and_eq_true,and_assoc]
  dsimp only [f] at b d
  rw [← a,← b,← c,← d]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,g⟩
    have h := Nat.mod_add_div (val A q.l x n) (2^K)
    rw [e,g,Nat.mod_add_div] at h
    exact h.symm
  · intro eq
    rw [eq];simp

noncomputable def read (e : Cell K ≃ Column (span K)) (A : Digit K) :=
  fun q c => see A q (e.symm c)

theorem tail (e : Cell K ≃ Column (span K)) (A : Digit K) (q : Carry K)
    (m x y n : ℕ) (hx : x < (2^K)^m) (hy : y < (2^K)^m) (hn : n < (2^K)^m) :
    done' ((strip e m x y n 0).foldl (read e A) q) = true ↔ need A q x y n := by
  induction m generalizing q x y n with
  | zero =>
    rw [pow_zero] at hx hy hn
    simp [strip,done',need,val,show x=0 by omega,show y=0 by omega,show n=0 by omega,Fin.ext_iff]
  | succ m ih =>
    rw [pow_succ] at hx hy hn
    rw [strip,List.foldl_cons,ih _ _ _ _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hy)
      ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hn)]
    simp only [read,Equiv.symm_apply_apply]
    simpa [need] using one A q x y n 0

end BitRace.PowerClass.Shift.Packed.LocalTest

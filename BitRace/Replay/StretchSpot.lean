import BitRace.Replay.StretchTable

/-! Extract D from the actual modulus: for each block above the low one,
keep its place value iff its digit is 152. The modulus accumulator, place
weight, phase and seen bit are finite and all run on the loading sweep. -/
namespace BitRace.PowerClass.Stretch.Nineteen

abbrev Control := Bool × Bool × Slot × Slot

def beginState : Control := (true,false,0,1)
def activate (q : Control) := q.2.1 && decide (q.2.2.1 = 4)

def bit (K n : ℕ) : ℕ := if n % 2^K = 152 then 1 else 0

def marked (K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | J+1, n => bit K n + 2^K * marked K J (n / 2^K)

def extract (K J n : ℕ) := 2^K * marked K (J-1) (n / 2^K)

theorem marked_bound (K J n : ℕ) : 152 * marked K J n ≤ n := by
  induction J generalizing n with
  | zero => rw [marked,Nat.mul_zero]; exact Nat.zero_le _
  | succ J ih =>
    have z : 152 * bit K n ≤ n % 2^K := by unfold bit;split <;> omega
    calc
      _ = 152 * bit K n + 2^K*(152*marked K J (n/2^K)) := by rw [marked];ring
      _ ≤ n%2^K+2^K*(n/2^K) := Nat.add_le_add z (Nat.mul_le_mul_left _ (ih _))
      _ = _ := Nat.mod_add_div _ _

theorem extract_bound (K J n : ℕ) : 152 * extract K J n ≤ n := by
  rw [extract,mul_left_comm]
  exact le_trans (Nat.mul_le_mul_left _ (marked_bound K (J-1) (n/2^K))) (Nat.mul_div_le _ _)

theorem vectors_fit {K J n : ℕ} (big : 28 ≤ n) (i : Slot) :
    left (extract K J n) i ≤ n ∧ right (extract K J n) i ≤ n := by
  have p := extract_bound K J n
  obtain ⟨l,r⟩ := shifted (extract K J n) i
  unfold shift at l r
  omega

def update (K : ℕ) (q : Control) (z : Block K) : Control :=
  (false, q.2.1 || (!q.1 && decide (z.val = 152)), q.2.2.1 + q.2.2.2 * z.val,
    q.2.2.2 * ((2^K : ℕ) : Slot))

def feeder (K : ℕ) : Feeder Control Slot K := fun q z _ =>
  (update K q z,
    fun i => low K (if q.1 then a i else if z.val = 152 then b i else 0),
    fun i => low K (if q.1 then c i else if z.val = 152 then d i else 0))

theorem residue {K J n : ℕ} (hn : n < (2^K)^J) (q : Control) (x : ℕ) :
    (build (feeder K) q J n x).1.2.2.1 = q.2.2.1 + q.2.2.2 * n := by
  induction J generalizing n q x with
  | zero =>
    rw [pow_zero] at hn
    rw [show n=0 by omega,build,Nat.cast_zero,mul_zero,add_zero]
  | succ J ih =>
    have lt : n/2^K < (2^K)^J := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ] at hn
    rw [build,ih lt]
    simp only [feeder,update,low]
    conv_rhs => rw [← Nat.mod_add_div n (2^K)]
    rw [Nat.cast_add,Nat.cast_mul]
    ring

theorem active_residue {K J n x : ℕ} (hn : n < (2^K)^J)
    (run : activate (build (feeder K) beginState J n x).1 = true) : n%19 = 4 := by
  simp only [activate,Bool.and_eq_true,decide_eq_true_eq,residue hn,beginState,
    one_mul,zero_add] at run
  exact (ZMod.natCast_eq_natCast_iff' n 4 19).mp run.2

end BitRace.PowerClass.Stretch.Nineteen

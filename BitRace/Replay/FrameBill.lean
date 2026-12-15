import BitRace.Replay.FrameTable

/-! For the fixed-width marked word, scanning, packing and running
the entire order guard fit in a single 1/64 share of b². -/
namespace BitRace.Frame
open EF.Criterion.Mont EF.Criterion.Sweep Marked.MontGuard WordScan

variable {b K N : ℕ}

def prefixFee (b : ℕ) := 2*b + 3*WordScan.width b + 6

def full (K n x : ℕ) :=
  prefixFee n.size + (Frame.cost K n x + total K (limbs n.size K))

theorem round_bound (hk : 16384 ≤ K) (hn : 8 ≤ N) :
    EF.Criterion.Sweep.cost (wide K) N ≤ 21*(K*N) := by
  unfold EF.Criterion.Sweep.cost wide
  have h := Nat.mul_le_mul_right N hk
  nlinarith

/-- The additional 6b+3 steps pay for restoring the stacks after
small-input dispatch. K is a single fixed choice for the entire machine. -/
theorem share {Q n x : ℕ} (hk : 16384 ≤ K) (factor : 236*Q ≤ K) (hb : 8*K ≤ n.size)
    (hx : x.size ≤ n.size) : Q * (full K n x + (6*n.size+3)) ≤ n.size^2 := by
  let N := limbs n.size K
  have kp : 0 < K := by omega
  obtain ⟨hn,lo,up⟩ := Marked.MontGuard.layout hk hb
  change 8 ≤ N at hn
  change n.size+2 ≤ K*N at lo
  change 4*(K*N) ≤ 5*n.size at up
  have xd : x.size/K+1 ≤ N := by
    have step : x.size/K ≤ (n.size+1)/K :=
      (Nat.le_div_iff_mul_le kp).mpr ((Nat.div_mul_le_self _ _).trans (by omega))
    unfold N limbs
    rw [show n.size+K+1=n.size+1+K by omega,Nat.add_div_right _ kp]
    exact Nat.succ_le_succ step
  let C := EF.Criterion.Sweep.cost (wide K) N
  have cmax : C ≤ 21*(K*N) := round_bound hk hn
  have pack : packCost K n ≤ 12*(K*N) := by
    change 5*n.size+8+N*(wide K+1) ≤ _
    have h := Nat.mul_le_mul_right N hk
    unfold wide
    nlinarith
  have feed : feedCost K N x.size ≤ K*N + N*C :=
    Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ xd)
  have turn : turnCost K N ≤ C := by
    change _ ≤ EF.Criterion.Sweep.cost (wide K) N
    unfold turnCost EF.Criterion.Sweep.cost
    nlinarith
  have head : prefixFee n.size ≤ 6*(K*N) := by unfold prefixFee WordScan.width; omega
  have guard : total K N = (5*N+6)*C := by unfold total stepCost C; ring
  have work : full K n x ≤ 19*(K*N) + (6*N+7)*C := by
    change prefixFee n.size + (packCost K n + (feedCost K N x.size + turnCost K N)
      + total K N) ≤ _
    rw [guard]
    nlinarith only [head,pack,feed,turn]
  have extra : 6*n.size+3 ≤ 7*(K*N) := by omega
  have bound : full K n x + (6*n.size+3) ≤ 151*(K*N^2) := by
    have h := Nat.mul_le_mul (show 6*N+7 ≤ 7*N by omega) cmax
    have w := Nat.mul_le_mul_left (K*N) hn
    nlinarith only [work,extra,h,w,Nat.zero_le (K*N^2)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*K by omega)
  calc
    _ ≤ 16*K * (Q * (151*(K*N^2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = 151*Q * (4*(K*N))^2 := by ring
    _ ≤ 151*Q * (5*n.size)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2)
    _ = (3775*Q) * n.size^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem uniform_share (Q : ℕ) :
    ∃ K : ℕ, 16384 ≤ K ∧ ∀ n x : ℕ, 8*K ≤ n.size → x.size ≤ n.size →
      Q * (full K n x + (6*n.size+3)) ≤ n.size^2 := by
  let K := max 16384 (236*Q)
  exact ⟨K,le_max_left _ _,fun _ _ => share (le_max_left _ _) (le_max_right _ _)⟩

theorem all_bound {n x : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (hx : x.size ≤ n.size) : 64 * full K n x ≤ n.size^2 := by
  have := share (Q := 64) hk (by omega) hb hx
  omega

end BitRace.Frame

import tools.e3.TenFermat

/-! 固定列数内，由寄存器中的模数决定平方次数。失配才拒绝，匹配只表示留给后继。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame
open BitRace.EF.Criterion ShapeTest.Power
open BitRace.Marked.MontGuard

def chain (K N n x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let y := chain K N n x j
    Mont.running K n y y N

variable {K N n x v : ℕ}

theorem chain_ok (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) (j : ℕ) :
    chain K N n x j < 2*n ∧ chain K N n x j ≡ (2^K)^N*v^(2^j) [MOD n] := by
  induction j with
  | zero => exact ⟨hx,by simpa [chain] using hv⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := Mont.redc ho hr ih.1 ih.1
    rw [pow_succ,pow_mul]
    exact ⟨a,LucasWatch.liftSquare ho ih.2 b⟩

def keep (K N n x : ℕ) :=
  if n+1=2^n.size then decide (chain K N n x n.size ≡ chain K N n x 1 [MOD n])
  else true

theorem equivalent (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) :
    keep K N n x = true ↔ (n+1=2^n.size → v^(2^n.size) ≡ v^2 [MOD n]) := by
  rw [keep]
  split
  · rename_i eq
    rw [decide_eq_true_eq,imp_iff_right eq]
    have a := (chain_ok ho hr hx hv n.size).2
    have b := (chain_ok ho hr hx hv 1).2
    rw [pow_one] at b
    constructor
    · intro h
      exact Nat.ModEq.cancel_left_of_coprime (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N).symm
        (a.symm.trans (h.trans b))
    · intro h
      exact a.trans ((h.mul_left _).trans b.symm)
  · rename_i no
    simp [no]

theorem preserves_prime (hp : n.Prime) (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hx : x < 2*n) :
    keep K N n x = true := by
  have hv : x ≡ (2^K)^N * decode n ((2^K)^N) x [MOD n] := by
    rw [mul_comm]
    exact represented ho.pos (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
  exact (equivalent ho hr hx hv).mpr (fun eq => prime_square hp eq _)

theorem sample_clear (c : Bool) : keep 16384 10 input (Marked.base [c]) = false := by
  have odd : Odd input := odd_ones exponent_prime.pos
  have big : 131072 ≤ input.size := by rw [input,size_ones];decide
  have sz : limbs input.size 16384 = 10 := by rw [input,size_ones,clock_example.1]
  have col : LucasWatch.columns 16384 input=10 := by rw [LucasWatch.columns,input,size_ones];decide
  have fit := LucasWatch.fit (by decide : 0 < 16384) odd.pos
  rw [col] at fit
  have hv := LucasWatch.marked odd 16384 (Marked.base [c])
  dsimp only at hv
  rw [sz] at hv
  have eq : input+1 = 2^input.size := by
    rw [input,size_ones,ones,Nat.sub_add_cancel (show 1 ≤ 2^exponent by exact Nat.one_le_pow _ _ (by decide))]
  apply Bool.eq_false_iff.mpr
  intro h
  have bad := (equivalent (v:=value c) odd fit.2.1 (marker_bound big c) hv).mp h eq
  rw [show input.size=exponent from size_ones _] at bad
  exact fails c bad

end BitRace.Replay.Composite.JetGate.TenFrame

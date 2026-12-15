import tools.e3.ForcePrime
import tools.e3.TenReject

/-! 连续平方时忽略中间判号。只把最后一次的负一结果交给出口。 -/
namespace BitRace.Replay.Composite.ForceLoop
open BitRace.EF.Criterion Sweep LucasSweep LucasWatch
variable {K N x n v : ℕ} {u a : Bits}

abbrev Stop := Verdict ⊕ Bool
abbrev Addr (K : ℕ) := LucasWatch.Place K ⊕ Stop
def entry (K : ℕ) : Addr K := .inl (LucasWatch.beginAt K)
def next (K : ℕ) : Stop → Cmd (Addr K)
  | .inl f => .getB fun b => if b.getD false then entry K else .inr (.inr (f true))
  | .inr z => .halt z

def code (d : Codec K) : Addr K → Cmd (Addr K) := LucasWatch.moduleCode d Sum.inl (next K)

def fee (K N L : ℕ) := L*(LucasSweep.bill K N+1)

theorem run (d : Codec K) (hk : 5 ≤ K) (hn : 0 < N) (ho : Odd n)
    (hr : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) (t : ℕ) :
    Runs (code d) (entry K) u (stack (ready d N x n) a) (tape t [])
      (timed (fee K N (t+1)) (.halt (decide (v^(2^(t+1))+1 ≡ 0 [MOD n])))) := by
  induction t generalizing v x with
  | zero =>
    rw [fee,zero_add,one_mul,timed_add]
    apply LucasWatch.square (LucasWatch.module_wired d Sum.inl (next K)) hk hn ho hr hu hx
    intro z _ hz f hf
    have flag := (hf true).trans (LucasWatch.decode ho (liftSquare ho hv hz) true)
    simp only [ite_true] at flag
    rw [show decide (v^(2^(0+1))+1 ≡ 0 [MOD n]) = f true by
      apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,flag];rfl]
    exact .getB (j:=fun b => if b.getD false then entry K else .inr (.inr (f true))) rfl
      (.halt rfl)
  | succ t ih =>
    rw [fee,Nat.succ_mul,add_comm _ (LucasSweep.bill K N+1),timed_add,timed_add]
    apply LucasWatch.square (LucasWatch.module_wired d Sum.inl (next K)) hk hn ho hr hu hx
    intro z l hz f _
    have r := ih l (liftSquare ho hv hz)
    rw [← pow_mul,← pow_succ'] at r
    exact .getB (j:=fun b => if b.getD false then entry K else .inr (.inr (f true))) rfl r

theorem rejected (d : Codec K) (hk : 5 ≤ K) (ho : Odd n) (hx : x < 2*n)
    {p s : ℕ} (hp : p.Prime) (dv : p ∣ n) (shape : p ≡ 1+2^(s+1) [MOD 2^(s+1+1)]) :
    let N := columns K n
    Runs (code d) (entry K) u (stack (ready d N x n) a) (tape s [])
      (timed (fee K N (s+1)) (.halt false)) := by
  obtain ⟨hn,hr,hu⟩ := fit (show 0 < K by omega) ho.pos
  have h := Marked.MontGuard.represented (x:=x) ho.pos
    (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left (columns K n))
  rw [mul_comm] at h
  have r := run (u:=u) (a:=a) d hk hn ho hr hu hx h s
  rw [decide_eq_false (BitRace.Force.impossible ho hp dv shape _)] at r
  exact r

end BitRace.Replay.Composite.ForceLoop

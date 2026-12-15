import LucasTrie

/-! 每个寄存状态包含两个有界整数和一个冻结标志。命中后继续消费控制位，
保留第一次命中的结果。先证有限状态上的数学转移，再接双栈指令。 -/
namespace BitRace.EF.Criterion.LucasRegister
open LucasSweep LucasTrie
open LucasWatch (Verdict used flags done)

variable {K N x n v : ℕ}
abbrev Reg (K N : ℕ) := Bool × Seed K N

def sign (d : Codec K) (s : Seed K N) := LucasStop.measure d (ready d N s.1.val s.2.val)

def advance (d : Codec K) (q : Reg K N) : Reg K N :=
  if q.1 then q else
    let s := q.2
    let y := seed K N (Mont.running K s.2.val s.1.val s.1.val N) s.2.val
    (done (sign d y),y)

def iterate (d : Codec K) : ℕ → Reg K N → Reg K N
  | 0,q => q
  | t+1,q => iterate d t (advance d q)

theorem frozen (d : Codec K) (t : ℕ) (s : Seed K N) :
    iterate d t (true,s) = (true,s) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [iterate,advance] using ih

variable (d : Codec K)

theorem signSeed (e : Full K) (hk : 5 ≤ K) (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) :
    sign d (seed K N x n) = flags n v := by
  have h := LucasStop.measure_input e d hk ho hr hu hx hv 0
  simpa [sign,seed,Nat.mod_eq_of_lt (show x < (2^K)^N by omega),
    Nat.mod_eq_of_lt (show n < (2^K)^N by omega),LucasSweep.input] using h

theorem result (e : Full K) (hk : 5 ≤ K) (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) (t : ℕ) :
    let j := used n v t
    ∃ z, z < 2*n ∧ z ≡ (2^K)^N*v^(2^j) [MOD n] ∧
      (iterate d (t+1) (false,seed K N x n)).2 = seed K N z n := by
  induction t generalizing x v
  all_goals
    let y := Mont.running K n x x N
    obtain ⟨hy,hc⟩ := Mont.redc ho hr hx hx
    have hs : y ≡ (2^K)^N*v^2 [MOD n] := LucasWatch.liftSquare ho hv hc
    have step : advance d (false,seed K N x n) = (done (flags n (v^2)),seed K N y n) := by
      have h := signSeed d e hk ho hr hu hy hs
      rw [← h]
      simp only [advance,Bool.false_eq_true,ite_false]
      simp only [seed,Nat.mod_eq_of_lt (show x < (2^K)^N by omega),
        Nat.mod_eq_of_lt (show n < (2^K)^N by omega),y]
    rw [iterate,step]
  case zero =>
    exact ⟨y,hy,by simpa [used] using hs,rfl⟩
  case succ t ih =>
    dsimp only
    rw [used]
    cases hit : done (flags n (v^2)) with
    | true =>
      rw [frozen,ite_eq_left rfl]
      exact ⟨y,hy,by simpa using hs,rfl⟩
    | false =>
      rw [ite_eq_right (by decide : ¬ false = true),pow_add,pow_one,pow_mul]
      exact ih hy hs

end BitRace.EF.Criterion.LucasRegister

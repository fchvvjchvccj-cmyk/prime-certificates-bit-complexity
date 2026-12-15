import BitRace.EF.Criterion.Schedule
import BitRace.EF.Criterion.Circuit

/-! 任意动作串及二进制模幂从预排两栈到后继的真实重放费用。 -/

namespace BitRace.EF.Criterion.Mont

open Sweep MulDigit BitRace.Replay

def action (K N : ℕ) := 2 + (N+1) * cost (wide K) N
def clock (K N j : ℕ) := j * action K N + 1

theorem action_eq (K N : ℕ) :
    action K N = (20*K+8)*N^2+(20*K+12)*N+6 := by unfold action cost wide; ring

theorem clock_succ (K N j : ℕ) :
    clock K N (j+1) = cost (wide K) N + (N * cost (wide K) N + clock K N j) + 1 + 1 := by
  unfold clock action
  ring

variable {K N y n z B x v : ℕ} {S : Type} {P : S → Cmd S}
  {e : Lane K ≃ Column (width K)} {d : Ext K} {p : Ports K S}
  {u a b : Bits} {tree : Tree}

theorem loop (h : Circuit P e d p) (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hz : z < 2*n) (hr : Represents K N n x v z)
    (hB : B < 2*n) (hb : Represents K N n x 1 B) (l : Bits)
    (r : ∀ y' t, t < 2*n → Represents K N n x (exponent v l) t →
      Runs P p.exit u (stack (sheet e d N 0 y' n t 0 B) a) b tree) :
    Runs P p.fetch u (stack (sheet e d N 0 y n z 0 B) a) (tape l b)
      (timed (clock K N l.length) tree) := by
  induction l generalizing y z v with
  | nil =>
    rw [tape, List.length_nil, clock, zero_mul, timed_succ]
    exact .getB h.fetch (r y z hz hr)
  | cons op l ih =>
    have hv : operand op z B < 2*n := by cases op <;> assumption
    have hm := resident h.step h.toFetch hN ho hR hz hv
      (fun t ht he => ih (y := operand op z B) ht (next_rep op ho hr hb he) r)
    have ha := align (y := y) (h.setup op) (h.toStep op) hm
    rw [tape,List.length_cons,clock_succ,timed_succ,timed_succ,
      timed_add (cost (wide K) N), timed_add (N * cost (wide K) N)]
    exact .getB h.fetch (.getB h.decode ha)

/-- 初始累积量和常驻底数共用同一个数值，两条轨道各自占位。
    即使指数为 1，也会收费一次以读取运算带终止标志。 -/
theorem power (h : Circuit P e d p) (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hv : 0 < v) (hB : B < 2*n) (hb : B ≡ x * (2^K)^N [MOD n])
    (r : ∀ y' t, t < 2*n → t ≡ x^v * (2^K)^N [MOD n] →
      Runs P p.exit u (stack (sheet e d N 0 y' n t 0 B) a) b tree) :
    Runs P p.fetch u (stack (sheet e d N 0 y n B 0 B) a) (tape (ops v) b)
      (timed (clock K N (Binary.calls v)) tree) := by
  obtain ⟨he,hl⟩ := ops_spec hv
  have hr : Represents K N n x 1 B := by simpa only [Represents,pow_one] using hb
  rw [← hl]
  apply loop h hN ho hR hB hr hB hr
  rw [he]
  exact r

end BitRace.EF.Criterion.Mont

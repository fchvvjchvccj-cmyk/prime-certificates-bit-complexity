import BitRace.EF.Criterion.MontFrame
import BitRace.EF.Criterion.Wiring

/-! 编译成实际重放指令的蒙哥马利乘法。允许两栈底有其他数据，
    不会读取整数或选择带。后继程序收到冗余代表和未改动的 y,n。 -/

namespace BitRace.EF.Criterion.Mont

open BitRace.Replay Sweep MulDigit

abbrev Place (K : ℕ) := PC (Mont.State K) (width K)
def start (K : ℕ) : Place K := .enter false (initial K)
def bill (K N : ℕ) := N * cost (width K) N

theorem bill_eq (K N : ℕ) : bill K N = (16*K+8)*N^2+4*N := by unfold bill cost width; ring

variable {K N x y n i : ℕ} {S : Type} {P : S → Cmd S}
  {e : Lane K ≃ Column (width K)} {ι : Place K → S} {exit : S} {u a b : Bits} {tree : Tree}

structure Wired (P : S → Cmd S) (e : Lane K ≃ Column (width K)) (ι : Place K → S) (exit : S) :
    Prop where
  inside : Connected P (Mont.rule e) ι
  next : ∀ q : State K, ι (.done q) = if q.mark then exit else ι (Mont.start K)

theorem from_round (h : Wired P e ι exit)
    (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n)
    (r : Runs P exit u (stack (rows e N 0 y n (running K n x y N) 0) a) b tree)
    (hi : i < N) :
    Runs P (ι (Mont.start K)) u (stack (Mont.frame e N x y n i) a) b
      (timed ((N-i) * cost (width K) N) tree) := by
  refine series (cs := Mont.frame e N x y n) (done := State.mark)
    h.inside h.next (fun _ hj => round e hn hR hx hy hj)
    (fun _ _ => length_rows _ _ _ _ _ _ _) ?_ hi
  rw [finish _ _ _ (by omega)]
  exact r

/-- 主接口。对所有结果满足范围和同余的后端都可接入，无额外栈整理。 -/
theorem multiply (h : Wired P e ι exit) (hN : 0 < N)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n)
    (r : ∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*y [MOD n] →
      Runs P exit u (stack (rows e N 0 y n z 0) a) b tree) :
    Runs P (ι (Mont.start K)) u (stack (rows e N x y n 0 1) a) b
      (timed (bill K N) tree) := by
  obtain ⟨hl,hc⟩ := redc ho hR hx hy
  simpa only [Mont.frame, pow_zero, Nat.div_one, running, Nat.sub_zero, bill] using
    from_round h (by omega) hR hx hy (r _ hl hc) hN

/-- 实际控制器的例子。后继是任意外部程序，外部地址可再跳回模乘机。 -/
def wire (exit : S) : Place K → Place K ⊕ S
  | .done q => if q.mark then .inr exit else .inl (Mont.start K)
  | p => .inl p

def moduleCode (e : Lane K ≃ Column (width K)) (exit : S)
    (next : S → Cmd (Place K ⊕ S)) : Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl s => command (Mont.rule e) (wire exit) s
  | .inr s => next s

theorem module_wired (e : Lane K ≃ Column (width K)) (exit : S)
    (next : S → Cmd (Place K ⊕ S)) :
    Wired (moduleCode e exit next) e (wire exit) (.inr exit) := by
  refine ⟨?_, fun q => rfl⟩
  intro s hs
  cases s with
  | done s => exact (hs s rfl).elim
  | _ => rfl

end BitRace.EF.Criterion.Mont

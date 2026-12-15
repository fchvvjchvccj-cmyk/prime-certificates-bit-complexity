import LucasFive
import LucasFocus

/-! 在换帧后的三轨栈上实际写入固定长度控制带，交付标准帧给指定后继。 -/
namespace BitRace.EF.Criterion.LucasSegment

open BitRace.Replay BitRace.Replay.Composite Sweep MulDigit LucasSweep
open LucasLive (five)
open LucasWatch (Verdict flags used done)
open LucasHandoff (Aux)

variable {K N n x v : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

namespace Band

variable (B : LucasPhase.Kernel K)

abbrev Addr (t : ℕ) (S : Type) :=
  LucasStop.Controller.Place B (Aux B (Fin (t+1) ⊕ S))

def jump {t : ℕ} (s : S) : Addr B t S := .inr (.inr (.inr (.inr s)))

variable (d : Codec K) (t : ℕ) (exit : Verdict → S) (next : S → Cmd (Addr B t S))

def slot (i : ℕ) : Addr B t S :=
  if hi : i < t+1 then .inr (.inr (.inr (.inl ⟨i,hi⟩)))
  else LucasStop.Controller.load B d _ []

def chain (i : ℕ) : Addr B t S :=
  if i = 0 then LucasStop.Controller.load B d _ [] else slot B d t (i-1)

def code : Addr B t S → Cmd (Addr B t S) :=
  LucasHandoff.program B d (fun f => .inr (exit f)) (fun
    | .inl i => .putB (decide (i.val < t)) (chain B d t i.val)
    | .inr s => next s)

def enter (f : Verdict) : Addr B t S :=
  if done f then jump B (exit f) else slot B d t t

theorem run (e : Full K) (hk : 5 ≤ K) (cov : B.Covers e d N) (hh : B.len ≤ N) (hn : 1 < N) (ho : Odd n)
    (hr : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs (code B d t exit next) (jump B (exit (flags n (v^(2^j))))) u
           (stack (ready d N z n) a) b tree) :
    Runs (code B d t exit next) (slot B d t t) u (stack (ready d N x n) a) b
      (timed (t+1 + LucasHandoff.bill K B.len N t (used n v t)) tree) := by
  rw [timed_add]
  apply LucasMove.loadTape _ (chain B d t) t
  · rw [slot,dite_eq_left (by omega : t < t+1)]
    change Cmd.putB (decide (t < t)) _ = _
    simp
  · intro i hi
    rw [chain,ite_eq_right (by omega : i+1 ≠ 0),Nat.add_sub_cancel,slot,dite_eq_left (by omega : i < t+1)]
    change Cmd.putB (decide (i < t)) _ = _
    simp [hi]
  · have h := LucasHandoff.wired B d (fun f => Sum.inr (α := Fin (t+1)) (exit f))
      (fun
        | .inl i => .putB (decide (i.val < t)) (chain B d t i.val)
        | .inr s => next s)
    exact LucasHandoff.untilCleanOn B h.1 h.2 e cov hk hh hn ho hr hu hx hv r

/-- 命中起点时，直接交付原帧。未命中才写带和执行平方。 -/
theorem fromFocus (B : LucasPhase.Kernel 16384) (t : ℕ) (exit : Verdict → S)
    (e : Full 16384) (ext : Mont.Ext 16384) (c : Codec 16384)
    (target : S → Cmd (Addr B t S)) (cov : B.Covers e c N) (hh : B.len ≤ N) (hn : 1 < N) (pn : 1 < n) (ho : Odd n)
    (hr : 4*n ≤ (2^16384)^N) (hu : (2^16384)^N ≤ 4*2^16384*n)
    (hx : x < 2*n) (hv : x ≡ (2^16384)^N*v [MOD n]) (miss : Early.auto n = false)
    (r : let j := if done (flags n v) then 0 else used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^N*v^(2^j) [MOD n] →
         Runs (code B c t exit target) (jump B (exit (flags n (v^(2^j))))) u
           (stack (ready c N z n) a) b tree) :
    Runs (LucasFocus.program e ext c (enter B c t exit) (code B c t exit target))
      (LucasFocus.go (.begin none)) u (stack (BitRace.Frame.ready e ext N n x) a) b
      (timed (LucasFocus.outward N + LucasFocus.inward N +
        (if done (flags n v) then 0 else t+1 + LucasHandoff.bill 16384 B.len N t (used n v t))) tree) := by
  rw [timed_add]
  apply LucasFocus.passed e ext c _ _ pn (by omega) miss
  have h : LucasStop.measure c (ready c N x n) = flags n v :=
    LucasStop.measure_input e c (by decide) ho hr hu hx hv 0
  rw [h,enter]
  cases hit : done (flags n v) with
  | true =>
    simp only [hit,ite_true,pow_zero,pow_one,timed] at r ⊢
    exact r x hx hv
  | false =>
    simp only [hit,Bool.false_eq_true,ite_false] at r ⊢
    exact run B c t exit target e (by decide) cov hh hn ho hr hu hx hv r

end Band

abbrev Addr (K t : ℕ) (S : Type) := Band.Addr (five K).kernel t S

/-- 装带指令也纳入旧三列的地址预算。换帧入口在两侧独立。 -/
theorem addresses (hk : 5 ≤ K) (S : Type) [Fintype S] (t : ℕ) (ht : t+1 ≤ 3188) :
    Fintype.card (Addr K t S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) ⊕ S) := by
  have h := LucasFive.room hk S
  simp only [Addr,Band.Addr,LucasStop.Controller.Place,Aux,Fintype.card_sum,Fintype.card_fin] at h ⊢
  omega

abbrev jump {t : ℕ} (s : S) : Addr K t S := Band.jump (five K).kernel s

variable (d : Codec K) (t : ℕ) (exit : Verdict → S) (next : S → Cmd (Addr K t S))

abbrev slot := Band.slot (S := S) (five K).kernel d t
abbrev chain := Band.chain (S := S) (five K).kernel d t
abbrev code := Band.code (five K).kernel d t exit next
abbrev enter := Band.enter (five K).kernel d t exit

theorem run (e : Full K) (hk : 5 ≤ K) (hh : 5 ≤ N) (ho : Odd n)
    (hr : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs (code d t exit next) (jump (exit (flags n (v^(2^j))))) u
           (stack (ready d N z n) a) b tree) :
    Runs (code d t exit next) (slot d t t) u (stack (ready d N x n) a) b
      (timed (t+1 + LucasHandoff.bill K 5 N t (used n v t)) tree) :=
  Band.run (five K).kernel d t exit next e hk ((five K).covers e d hh) hh (by omega) ho hr hu hx hv r

/-- 命中起点时，直接交付原帧。未命中才写带和执行平方。 -/
theorem fromFocus (e : Full 16384) (ext : Mont.Ext 16384) (c : Codec 16384)
    (target : S → Cmd (Addr 16384 t S)) (hh : 5 ≤ N) (pn : 1 < n) (ho : Odd n)
    (hr : 4*n ≤ (2^16384)^N) (hu : (2^16384)^N ≤ 4*2^16384*n)
    (hx : x < 2*n) (hv : x ≡ (2^16384)^N*v [MOD n]) (miss : Early.auto n = false)
    (r : let j := if done (flags n v) then 0 else used n v t
         ∀ z : ℕ, z < 2*n → z ≡ (2^16384)^N*v^(2^j) [MOD n] →
         Runs (code c t exit target) (jump (exit (flags n (v^(2^j))))) u
           (stack (ready c N z n) a) b tree) :
    Runs (LucasFocus.program e ext c (enter c t exit) (code c t exit target))
      (LucasFocus.go (.begin none)) u (stack (BitRace.Frame.ready e ext N n x) a) b
      (timed (LucasFocus.outward N + LucasFocus.inward N +
        (if done (flags n v) then 0 else t+1 + LucasHandoff.bill 16384 5 N t (used n v t))) tree) :=
  Band.fromFocus (five 16384).kernel t exit e ext c target ((five 16384).covers e c hh) hh (by omega) pn ho hr hu hx hv miss r

/-- 起点未命中时的真实费用上界。允许独立后继继续使用余量。 -/
theorem budget (t j extra : ℕ) (ht : t+1 ≤ 3188) (hj : j ≤ t+1) (he : extra ≤ 2300938) :
    166318246 + 2064460 + (t+1 + LucasHandoff.bill 16384 5 9 t j) + extra + 1 ≤
      11453802336 + 49153 := by
  have h := LucasHandoff.no_loss 16384 5 9 t j (by decide) hj
  rw [LucasCache.total_eq] at h
  norm_num [cost,bits] at h
  have : ((t+1)*9+1)/2 ≤ 14346 := by omega
  omega

end BitRace.EF.Criterion.LucasSegment

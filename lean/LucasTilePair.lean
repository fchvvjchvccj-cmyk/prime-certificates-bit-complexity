import LucasTileSweep

/-! 固定 H 列的宽窗口在原窄帧上执行双轮融合。窗口数和平方段长不进入控制类型。
当 H=2 时，一趟覆盖四个原基数数位，允许跨过平方边界。 -/
namespace BitRace.EF.Criterion.LucasTilePair
open BitRace.Replay Sweep LucasSweep LucasPair
open LucasBridge (Mode)
open LucasTiles (encode width)

variable {K H N x n v t : ℕ} {S : Type} {a b u : Bits} {tree : Tree}
abbrev Node (K H : ℕ) := PC (LucasPair.State (K*H) × Look (K*H)) (width K H)
abbrev Place (K H : ℕ) (S : Type) := (Option (Core (K*H)) ⊕ (Mode × Node K H)) ⊕ S

def route : LucasBridge.Addr (K*H) S → Place K H S
  | .inl (.inl p) => .inl (.inl p)
  | .inl (.inr (m,.enter false q)) => .inl (.inr (m,.enter false q))
  | .inr s => .inr s
  | _ => .inl (.inl none)

def entry (K H : ℕ) (S : Type) : Place K H S := route (LucasBridge.start (K*H) S)

def send (out : S) (m : Mode) : Node K H → Place K H S
  | .done (q,l) => route (LucasBridge.after out m (core q) l.2)
  | p => .inl (.inr (m,p))

variable (d : Codec K) (e : Codec (K*H)) (out : S) (next : S → Cmd (Place K H S))

noncomputable def program : Place K H S → Cmd (Place K H S)
  | .inl (.inl p) => .getB (fun o => route (LucasBridge.branch out p o))
  | .inl (.inr (m,q)) => command (LucasTileSweep.rule (encode d e) (LucasBridge.engine e m)) (send out m) q
  | .inr s => next s

theorem connected (m : Mode) : Connected (program d e out next)
    (LucasTileSweep.rule (encode d e) (LucasBridge.engine e m)) (send out m) := by
  intro s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

variable [NeZero H]

def meter (N : ℕ) (u a : Bits) : LucasBridge.Meter e out N (cost (width K H) N) where
  holds q l b tree := Runs (program d e out next) (route q) u (stack (l.map (encode d e)) a) b tree
  read p l b tree r := Runs.getB (j := fun o => route (LucasBridge.branch out p o)) rfl r
  round m s l b tree hl r := by
    rw [← hl,← List.length_map (f := encode d e)]
    apply both_runs (connected d e out next m) (l.map (encode d e)) (q := (s,none,none))
    rw [LucasTileSweep.correct _ (LucasTiles.injective d e),LucasBridge.engine,LucasWatch.attached]
    exact r

def total (K H N L : ℕ) := trips (L*N)*cost (width K H) N + L

theorem run (hN : 1 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^(H*N)) (hx : x < 2*n)
    (hv : x ≡ (2^K)^(H*N)*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^(H*N)*v^(2^(t+1)) [MOD n] →
      Runs (program d e out next) (.inr out) u (stack (ready d (H*N) z n) a) b tree) :
    Runs (program d e out next) (entry K H S) u (stack (ready d (H*N) x n) a)
      (tape t b) (timed (total K H N (t+1)) tree) := by
  have eq : (2^K)^(H*N) = (2^(K*H))^N := by rw [pow_mul,← pow_mul 2 K H]
  rw [eq] at hr hv r
  rw [stack,← LucasTiles.same d e]
  apply LucasBridge.paid (meter d e out next N u a) hN ho hr hx hv
  intro z hz hz'
  simpa only [meter,route,stack,LucasTiles.same] using r z hz hz'

theorem finite (K H : ℕ) (S : Type) [Fintype S] :
    ∃ k, ∃ j : BitRace.Replay.Addr (Place K H S) ≃ Fin (k+1), j (active (entry K H S)) = 0 :=
  BitRace.Replay.addresses (entry K H S)

end BitRace.EF.Criterion.LucasTilePair

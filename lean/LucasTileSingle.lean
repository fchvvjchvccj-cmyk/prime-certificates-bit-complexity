import LucasTileSweep

/-! 单轮窗口只保留一份蒙哥马利状态。每个平方需要 N 次往返，
窗口之间的进位、乘数、约化因子和终止标志均由原 step 的状态传递。 -/
namespace BitRace.EF.Criterion.LucasTileSingle
open BitRace.Replay Sweep LucasSweep
open LucasTiles (encode width)
variable {K H N x n v t : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

abbrev Node (K H : ℕ) := PC (Mont.State (K*H)) (width K H)
abbrev Place (K H : ℕ) (S : Type) := Option (Node K H ⊕ S)

def enter (q : Mont.State (K*H)) : Place K H S := some (.inl (.enter false q))
def entry (K H : ℕ) (S : Type) : Place K H S := enter (boot true 0)

def send : Node K H → Place K H S
  | .done q => if q.mark then none else enter (boot false q.prior)
  | p => some (.inl p)

variable (d : Codec K) (e : Codec (K*H)) (out : S) (next : S → Cmd (Place K H S))

noncomputable def program : Place K H S → Cmd (Place K H S)
  | none => .getB (choose (entry K H S) (some (.inr out)))
  | some (.inl p) => command (LucasTileSweep.rule (encode d e) (step e)) send p
  | some (.inr s) => next s

theorem connected : Connected (program d e out next) (LucasTileSweep.rule (encode d e) (step e)) send := by
  intro s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

def total (K H N L : ℕ) := L*(N*cost (width K H) N+1)
variable [NeZero H]

variable {T : Type} {P : T → Cmd T} {ι : Place K H S → T}

theorem square (h : Connected P (LucasTileSweep.rule (encode d e) (step e)) (ι ∘ send))
    (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^(H*N)) (hx : x < 2*n)
    (r : ∀ z, z < 2*n → (2^K)^(H*N)*z ≡ x*x [MOD n] →
      Runs P (ι none) u (stack (ready d (H*N) z n) a) b tree) :
    Runs P (ι (entry K H S)) u (stack (ready d (H*N) x n) a) b
      (timed (N*cost (width K H) N) tree) := by
  have eq : (2^K)^(H*N) = (2^(K*H))^N := by rw [pow_mul,← pow_mul 2 K H]
  rw [eq] at hr r
  obtain ⟨hz,hc⟩ := Mont.redc ho hr hx hx
  obtain ⟨q,l,hq,hl,hs⟩ := trajectory e (by omega) hr hx
  suffices aux : ∀ i, i < N →
      Runs P (ι (enter (q i))) u (stack ((l i).map (encode d e)) a) b
        (timed ((N-i)*cost (width K H) N) tree) by
    simpa only [hq,hl,entry,stack,LucasTiles.same,Nat.sub_zero] using aux 0 hN
  intro i hi
  induction he : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    obtain ⟨len,hw⟩ := hs i hi
    have hlen : ((l i).map (encode d e)).length = N := by rw [List.length_map,len]
    rw [show j = 1+(N-(i+1)) by omega,add_mul,one_mul,timed_add]
    have lift := both_runs h ((l i).map (encode d e)) (q := q i)
      (x := u) (a := a) (b := b) (tree := timed ((N-(i+1))*cost (width K H) N) tree)
    rw [hlen,LucasTileSweep.correct _ (LucasTiles.injective d e)] at lift
    apply lift
    dsimp only [Function.comp_apply]
    rw [send]
    split at hw
    next last =>
      rw [hw.1,ite_eq_left rfl,hw.2,show N-(i+1)=0 by omega,zero_mul,stack,LucasTiles.same]
      exact r _ hz hc
    next more =>
      rw [hw.1,ite_eq_right (by decide : ¬ false=true),hw.2.1,hw.2.2]
      exact ih (N-(i+1)) (by omega) (i := i+1) (by omega) rfl

theorem execute (h : Connected P (LucasTileSweep.rule (encode d e) (step e)) (ι ∘ send))
    (gate : P (ι none) = .getB (choose (ι (entry K H S)) (ι (some (.inr out)))))
    (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^(H*N)) (hx : x < 2*n)
    (hv : x ≡ (2^K)^(H*N)*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^(H*N)*v^(2^(t+1)) [MOD n] →
      Runs P (ι (some (.inr out))) u (stack (ready d (H*N) z n) a) b tree) :
    Runs P (ι (entry K H S)) u (stack (ready d (H*N) x n) a)
      (tape t b) (timed (total K H N (t+1)) tree) := by
  induction t generalizing x v with
  | zero =>
    rw [total,zero_add,one_mul,timed_add]
    apply square d e h hN ho hr hx
    intro z hz he
    rw [timed_succ]
    apply Runs.getB gate
    exact r z hz (by simpa using LucasWatch.liftSquare ho hv he)
  | succ t ih =>
    rw [show total K H N (t+1+1) = N*cost (width K H) N + (total K H N (t+1)+1) by
      unfold total;ring,timed_add]
    apply square d e h hN ho hr hx
    intro z hz he
    rw [timed_succ,tape,List.replicate_succ,List.cons_append]
    apply Runs.getB gate
    apply ih hz (LucasWatch.liftSquare ho hv he)
    intro w hw hw'
    apply r w hw
    rw [pow_succ' 2 (t+1),pow_mul v]
    exact hw'

theorem run (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^(H*N)) (hx : x < 2*n)
    (hv : x ≡ (2^K)^(H*N)*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^(H*N)*v^(2^(t+1)) [MOD n] →
      Runs (program d e out next) (some (.inr out)) u (stack (ready d (H*N) z n) a) b tree) :
    Runs (program d e out next) (entry K H S) u (stack (ready d (H*N) x n) a)
      (tape t b) (timed (total K H N (t+1)) tree) :=
  execute d e out (ι := id) (connected d e out next) rfl hN ho hr hx hv r

end BitRace.EF.Criterion.LucasTileSingle

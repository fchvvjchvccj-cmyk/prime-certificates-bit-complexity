import BitRace.Replay.LogPlan

/-! 用同一趟五轨整理同时读取模数结构。在第一次平方前分流，未命中则走原始算术表。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n N x b M p : ℕ} {z : Bits} {Q S : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {F : Rewrite K} {w : ℕ → ℕ}


structure Scout (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (M : ℕ) (Q : Type) where
  init : Q
  read : Frame.Watch.Observe Q (wide K)
  stop : Q → Bool
  kill : ℕ → Bool
  report : ∀ n x, M ≤ n.size → Odd n →
    stop ((Frame.ready e d (limbs n.size K) n x).foldl read init) = kill n
  sound : ∀ n : ℕ, M ≤ n.size → Odd n → kill n = true → ¬ n.Prime

namespace Scout
variable (D : Scout e d M Q) (T : Engine e d F M w S)

def next (D : Scout e d M Q) (S : Type) (s : Bool × Q) :
    Board K ⊕ Option S := if D.stop s.2 then .inr none else bodyAt 0 (body K)

def change :=
  Frame.Watch.table (act (Frame.Watch.watch (first e d F) D.read)) (D.next S) T.guardCode

def start (D : Scout e d M Q) : Sweep.PC (Bool × Q) (wide K) := .enter false (true,D.init)

def trip (K b : ℕ) := Sweep.cost (wide K) (limbs b K)
def passTime (n : ℕ) (z : Bits) :=
  if D.kill n then trip K n.size else total K (limbs n.size K)+T.used n z
def passYes (n : ℕ) (z : Bits) := if D.kill n then false else T.ok n z

theorem first_run (hk : 16384 ≤ K) (hm : 8*K ≤ M) (lenOk : Fits F M w)
    (big : M ≤ n.size) (ho : Odd n) (len : z.length=w n.size) :
    Runs (D.change T) (.inl D.start) []
      (stack (Frame.ready e d (limbs n.size K) n (Marked.base z)) []) []
      (TwoTests.ticks (D.passTime T n z) (D.passYes T n z)) := by
  let N := limbs n.size K
  have hb := hm.trans big
  have hN : 0<N := lt_of_lt_of_le (by decide : 0<8) (Marked.MontGuard.layout hk hb).1
  obtain ⟨lo,hi⟩ := lenOk _ big
  rw [← len] at lo hi
  let y := Marked.base (F.word n z)
  have ht := (Marked.interval (F.word n z)).2
  rw [F.len _ _ lo] at ht
  have hy : y<n := ht.trans_le (Nat.lt_size.mp hi)
  have rep := represented (x:=y) ho.pos
    (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
  have step (tree : Replay.Tree) := Frame.Watch.execute (Frame.Watch.watch (first e d F) D.read) (D.next S)
    (L:=T.guardCode) (true,D.init) (Frame.ready e d N n (Marked.base z)) (u:=[]) (a:=[]) (b:=[]) (tree:=tree)
  simp only [Frame.Watch.watched,aligned F lo hN] at step
  have report := D.report n (Marked.base z) big ho
  simp only [next,show D.stop ((Frame.ready e d N n (Marked.base z)).foldl D.read D.init) = D.kill n from report] at step
  simp only [Frame.ready,sheet_length] at step
  by_cases test : D.kill n = true
  · unfold passTime passYes
    rw [ite_eq_left test,ite_eq_left test]
    simp only [test,ite_true] at step
    have out : Runs T.guardCode (.inr none) []
        (stack (sheet e d N y y n 0 1 y) []) [] (TwoTests.ticks 0 false) := .halt rfl
    have done := step _ out
    rw [Frame.timed_ticks,add_zero] at done
    exact done
  · unfold passTime passYes
    rw [ite_eq_right test,ite_eq_right test]
    simp only [test] at step
    have h := from_body hN ho (Marked.MontGuard.fits hk hb) hy rep (T.at_exit big ho len)
    have done := step _ h
    rw [Frame.timed_ticks,Frame.timed_ticks,←add_assoc] at done
    have price : total K N = Sweep.cost (wide K) N +
        (N*Sweep.cost (wide K) N+4*stepCost K N+Sweep.cost (wide K) N) := by
      unfold total stepCost
      ring
    rw [price]
    exact done

end Scout

end BitRace.Focus

import BitRace.Replay.EighthCodec
import BitRace.Replay.FrameWatch

/-! 首列标记和三位选择字一共四次弹栈。拒绝时无需还原，
    继续时恰用四次压栈恢复整个交错帧。 -/

namespace BitRace.Frame.Eighth

open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont
open Marked.MontGuard Dispatch

noncomputable section
inductive Probe where
  | mark
  | start
  | second (a : Bool)
  | third (a b : Bool)
  | drop
  | back3 (a b c : Bool)
  | back2 (a b : Bool)
  | back1 (a : Bool)
  | endmark
  deriving Fintype
end

variable {S : Type}
section
variable (L : S → Cmd S) (q : S) (u : Column 3)

def table : Probe ⊕ S → Cmd (Probe ⊕ S)
  | .inl .mark => .getA (fun _ => .inl .start)
  | .inl .start => .getA fun a => .inl (.second (a.getD false))
  | .inl (.second a) => .getA fun b => .inl (.third a (b.getD false))
  | .inl (.third a b) => .getA fun x =>
    let c := x.getD false
    if [a,b,c] = u.val then .inl (.back3 a b c) else .inl .drop
  | .inl .drop => .halt false
  | .inl (.back3 a b c) => .putA c (.inl (.back2 a b))
  | .inl (.back2 a b) => .putA b (.inl (.back1 a))
  | .inl (.back1 a) => .putA a (.inl .endmark)
  | .inl .endmark => .putA true (.inr q)
  | .inr s => Watch.lift (L s)

theorem resume {s : S} {x a b : Bits} {t : Tree}
    (r : Runs L s x a b t) : Runs (table L q u) (.inr s) x a b t := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

def charge (tag : Bool) (t : ℕ) := if tag then t+8 else 4

theorem bits3 (c : Column 3) : ∃ a b d, c.val = [a,b,d] := by
  obtain ⟨l,h⟩ := c
  match l with
  | a::b::d::[] => exact ⟨a,b,d,rfl⟩
  | [] | _::[] | _::_::[] | _::_::_::_::_ => simp at h

theorem inspect {a b x : Bits} {t : ℕ} {ok : Bool} {v : Column 3}
    (r : Runs L q x (true :: (v.val ++ a)) b (TwoTests.ticks t ok)) :
    Runs (table L q u) (.inl .mark) x (true :: (v.val ++ a)) b
      (TwoTests.ticks (charge (decide (v = u)) t) (decide (v = u) && ok)) := by
  obtain ⟨i,j,k,h⟩ := bits3 v
  rw [h] at r ⊢
  by_cases eq : v = u
  · simp only [decide_eq_true eq,charge,↓reduceIte,Bool.true_and]
    subst v
    refine .getA rfl (.getA rfl (.getA rfl (.getA rfl ?_)))
    change Runs (table L q u) (if [i,j,k]=u.val then .inl (.back3 i j k) else .inl .drop) _ a _ _
    rw [ite_eq_left h.symm]
    exact .putA rfl (.putA rfl (.putA rfl (.putA rfl (resume L q u r))))
  · have ne : [i,j,k] ≠ u.val := fun he => eq (Subtype.ext (h.trans he))
    rw [decide_eq_false eq,charge,ite_eq_right Bool.false_ne_true,Bool.false_and]
    refine .getA rfl (.getA rfl (.getA rfl (.getA rfl ?_)))
    change Runs (table L q u) (if [i,j,k]=u.val then .inl (.back3 i j k) else .inl .drop) _ a _ _
    rw [ite_eq_right ne]
    exact .halt rfl

end

variable {K M : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  {c : Fin 8 ≃ Column 3} (J : Job e d M S)

def keep (i : Fin 8) (z : Bits) := decide (head (Marked.base z) = i)

def gate (tag : Front d c) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (i : Fin 8) :
    Job e d M (Probe ⊕ S) where
  L := table J.L J.q (c i)
  q := .inl .mark
  yes n z := keep i z && J.yes n z
  steps n z := charge (keep i z) (J.steps n z)
  run n z live := by
    have r := J.run n z live
    have hn := (Marked.MontGuard.layout hk (hm.trans live.1)).1
    obtain ⟨l,h⟩ := top tag e (by omega) (show 0 < limbs n.size K by omega) n (Marked.base z)
    rw [h] at r ⊢
    simpa only [Equiv.apply_eq_iff_eq,keep] using
      inspect J.L J.q (c i) (v := c (head (Marked.base z))) r

theorem safe (tag : Front d c) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (i : Fin 8)
    (ok : J.Safe) : (gate J tag hk hm i).Safe :=
  fun n z live hit => ok n z live (Bool.and_eq_true_iff.mp hit).2

end BitRace.Frame.Eighth

import BitRace.Replay.SixWindow
import BitRace.Replay.FrameAware

/-! 只要求真实需要认证分解的成功字取得相应分解。其他分支用窗口定理，
    高阶字的并集覆盖直接在同一棵树上证明。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth.Window

open Dispatch Frame.Watch EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep

inductive Plan where
  | direct (l : List ℕ)
  | joint (s u j cap : ℕ) (l : List ℕ)

def admissible (n : ℕ) : Plan → Prop
  | .direct _ => True
  | .joint s u j _ _ => Valid n s u j

def requests (n a : ℕ) : Plan → Option (List ℕ)
  | .direct l => some l
  | .joint s u j cap l => needs (route n a s u j cap) l

def eval (auth : ℕ → Bool) (n a : ℕ) : Plan → Bool
  | .direct l => (select auth n a l).yes
  | .joint s u j cap l => answer auth n a s u j cap l

variable {n a K B M : ℕ} {z : Bits} {auth : ℕ → Bool} {plan : Plan}

theorem eval_eq (v : admissible n plan) (hb : 6 ≤ n.size) (lo : 0 < a) (lt : a < n)
    (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q) :
    eval auth n a plan =
      match requests n a plan with
      | none => decide n.Prime
      | some l => (test auth n a l).yes := by
  cases plan with
  | direct _ => exact select_eq safe
  | joint _ _ _ _ _ => exact Window.exact v hb lo lt check safe

theorem sound (v : admissible n plan) (hb : 6 ≤ n.size) (lo : 0 < a) (lt : a < n)
    (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q)
    (yes : eval auth n a plan = true) : n.Prime := by
  rw [eval_eq v hb lo lt check safe] at yes
  split at yes
  · exact of_decide_eq_true yes
  · exact Reuse.sound safe yes

def Supply (auth : ℕ → Bool) (n a : ℕ) (plan : Plan) : Prop :=
  ∀ l, requests n a plan = some l →
    ∃ v, Split n v l ∧ v ≤ 2^(n.size/4) ∧ ∀ q ∈ l, q=2 ∨ auth q = true

theorem total (hm : 131072 ≤ M) (live : reached K M n z) (hp : n.Prime) (high : great K n z)
    (v : admissible n plan) (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q)
    (enough : Supply auth n (current K n z) plan) : eval auth n (current K n z) plan = true := by
  obtain ⟨lo,lt⟩ := Sixth.range (by omega) live
  rw [eval_eq v (by have := live.1;omega) lo lt check safe]
  split
  · exact decide_eq_true hp
  next l h =>
    obtain ⟨w,sp,bnd,all⟩ := enough l h
    have : Fact n.Prime := ⟨hp⟩
    apply complete hp sp all bnd lo lt
    rw [current,Marked.MontGuard.decode,ZMod.natCast_zmod_val]
    exact high

variable {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (A : Aware e d M B S)

def Realizes (auth : ℕ → Bool) : Prop :=
  ∀ n z, reached K M n z → ∃ P, admissible n P ∧
    A.yes n z = eval auth n (current K n z) P ∧
    (n.Prime → great K n z → Supply auth n (current K n z) P)

theorem block {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    [Fintype S] (A : Aware e d M B S) (hm : 131072 ≤ M)
    (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q)
    (works : Realizes A auth)
    (time : ∀ n z, reached 16384 M n z → 23*(26*n.size+A.steps n z) ≤ 15*n.size^2) :
    D3.Frozen := by
  apply A.block hm _ _ time
  · intro n z live yes
    obtain ⟨_,v,eq,_⟩ := works n z live
    obtain ⟨lo,lt⟩ := Sixth.range (by omega) live
    exact sound v (by have := live.1;omega) lo lt check safe (eq.symm.trans yes)
  · intro n z hp live high
    obtain ⟨_,v,eq,sp⟩ := works n z live
    exact eq.trans (total hm live hp high v check safe (sp hp high))

end BitRace.ShortOrder.Prefix.Reuse.Sixth.Window

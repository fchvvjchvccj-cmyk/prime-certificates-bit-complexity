import BitRace.Replay.SixCross

/-! 带上限的窗口分流。先查免前驱幂的双符号窗口。只有强根有机会缩到上限
    以内时才为联合筛计算六分之一幂。弱根直接回到已消费两项的状态。 -/

namespace BitRace.ShortOrder.Prefix.Reuse.Sixth.Window

open PlusTrace.Cross

variable {n s u j a Z : ℕ} {l : List ℕ} {auth : ℕ → Bool}

def rear (s u : ℕ) := width (s+2) u 3
def best (n s u j : ℕ) :=
  min (front (3^j) ((n-1)/(2*3^j))) (width (s+2) u (3^j))

inductive Way where
  | free
  | narrow
  | stop
  | carry (f : ℕ)
  | ordinary
  deriving DecidableEq

def route (n a s u j Z : ℕ) : Way :=
  if rear s u ≤ Z then .free
  else if 1 < j ∧ best n s u j ≤ Z then
    let f := slot ((a : ZMod n)^((n-1)/6))
    if f = 0 then .stop
    else if f = 3 ∨ f = 6 then .narrow else .carry f
  else .ordinary

def answer (auth : ℕ → Bool) (n a s u j Z : ℕ) (l : List ℕ) : Bool :=
  match route n a s u j Z with
  | .free => Free.basic n s u
  | .narrow => choose n s u (3^j)
  | .stop => false
  | .carry f => (rest auth n a l ((n-1)/6) f).yes
  | .ordinary => (select auth n a l).yes

/-- 仅这两类路径会消费认证列表。余项在运行时按需生成。 -/
def needs (w : Way) (l : List ℕ) : Option (List ℕ) :=
  match w with
  | .carry _ => some (2::3::l)
  | .ordinary => some l
  | _ => none

def span (n s u j : ℕ) : Way → ℕ
  | .free => rear s u
  | .narrow => best n s u j
  | _ => 0

theorem bounded : span n s u j (route n a s u j Z) ≤ Z := by
  unfold route
  split
  next h => exact h
  split
  next h =>
    dsimp only
    split
    · exact Nat.zero_le _
    split
    · exact h.2
    · exact Nat.zero_le _
  next => exact Nat.zero_le _

theorem skip (big : Z < rear s u) (no : j ≤ 1 ∨ Z < best n s u j) :
    route n a s u j Z = .ordinary := by
  rw [route,ite_eq_right big.not_ge,ite_eq_right (by omega)]

theorem fit (h : route n a s u j Z = .narrow) :
    let C := front (3^j) ((n-1)/(2*3^j))
    let H := width (s+2) u (3^j)
    if C ≤ H then C ≤ Z else H ≤ Z := by
  have b := bounded (n := n) (a := a) (s := s) (u := u) (j := j) (Z := Z)
  rw [h,span,best] at b
  dsimp only
  split <;> omega

structure Valid (n s u j : ℕ) : Prop where
  eq : n+1=2^(s+2)*u
  mod4 : n%4=3
  odd : Odd u
  mod3 : n%3=1
  div : 3^j ∣ n-1

theorem exact (v : Valid n s u j) (hb : 6 ≤ n.size) (lo : 0 < a) (lt : a < n)
    (check : auth 3 = true) (safe : ∀ q, auth q = true → Nat.Prime q) :
    answer auth n a s u j Z l =
      match needs (route n a s u j Z) l with
      | none => decide n.Prime
      | some r => (test auth n a r).yes := by
  have eq : n-1=6*((n-1)/6) := by have := v.mod3;have := v.mod4;omega
  unfold answer route
  by_cases hf : rear s u ≤ Z
  · simp only [ite_eq_left hf,needs]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using Free.basic_iff v.eq v.mod4 v.odd v.mod3
  simp only [ite_eq_right hf]
  by_cases can : 1 < j ∧ best n s u j ≤ Z
  case neg => simp only [ite_eq_right can,needs,select_eq safe]
  simp only [ite_eq_left can]
  by_cases bad : slot ((a:ZMod n)^((n-1)/6)) = 0
  · have np : ¬ n.Prime := fun hp => match_prime hp eq lo lt bad
    simp [needs,bad,np]
  simp only [ite_eq_right bad]
  by_cases strong : slot ((a:ZMod n)^((n-1)/6)) = 3 ∨ slot ((a:ZMod n)^((n-1)/6)) = 6
  · have act := choose_iff v.eq v.mod4 v.odd (show Odd (3^j) from (show Odd (3:ℕ) by decide).pow)
      v.div (left (by omega) eq v.div strong)
    simp only [ite_eq_left strong,needs]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using act
  simp only [ite_eq_right strong,needs]
  have ans := equivalent (l := l) hb eq lo lt check safe
  rw [after,ite_eq_right bad] at ans
  exact ans

end BitRace.ShortOrder.Prefix.Reuse.Sixth.Window

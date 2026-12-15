import BitRace.Replay.SameWord

/-! 同一模数、同一入口与同一随机字。显式区分普通投影、优先查二与后续备用。 -/

namespace BitRace.Frame.Factor.Half.SameWord
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
open StackSaving SquarePart.EndSign
variable {w s i X m : ℕ}


structure Challenge (n : ℕ) : Prop where
  large : 1<n
  odd : Odd n
  fit : rest n 3 < root n 3
  two : (2:ZMod n)^(n-1) ≠ 1
  choose : ∀ w r s : ℕ, 2 ≤ w → r < 8 → s.Coprime n →
    ∃ i < 2^w, let X := word w r i
               let a := (↑(X*s%n) : ZMod n)
               X.Coprime n ∧ a^12 ≠ 1 ∧ a^(n-1) ≠ 1

structure Hard (P : Focus.Pattern K 3) (hk : 6 ≤ K) (M n : ℕ) (z : Bits) : Prop where
  fixed : Focus.replace P n z=z
  live : Focus.live (Focus.set hk P) M (Focus.Sample.width 3) n z
  unit : (Marked.base z).Coprime n
  miss : (↑(current K n z):ZMod n)^(n-1)≠1
  fit : rest n 3<root n 3
  original : Late n (current K n z) (root n 3) (rest n 3)
  priority : Late n 2 (root n 3) (rest n 3)
  closes : route n (root n 3) (rest n 3) = .reject

theorem materialize (h : Challenge n) (hm : 131072 ≤ M) (big : M ≤ n.size)
    (P : Focus.Pattern K 3) (hk : 6 ≤ K) : ∃ z, Hard P hk M n z := by
  let f := Focus.Sample.width 3 n.size
  have long : 5≤f := by
    have := (Focus.Sample.logarithm (hm.trans big)).1
    unfold f Focus.Sample.width Focus.Sample.amount
    nlinarith
  obtain ⟨i,lt,cp,pre,miss⟩ := h.choose (f-3) (slot P n) (Dispatch.scale K n).val
    (by omega) (slot_lt _ _) (invert h.odd K)
  obtain ⟨z,len,eq,base⟩ := realize P n lt
  have len' : z.length=f := by omega
  rw [←base] at cp pre miss
  have path : Focus.live (Focus.set hk P) M (Focus.Sample.width 3) n z := by
    refine ⟨big,h.odd,len',?_⟩
    change Frame.reject K n (Marked.base (Focus.replace P n z)) = false
    rw [eq]
    exact passes h.odd cp pre
  have bad : (↑(current K n z):ZMod n)^(n-1)≠1 := by
    rw [current,decode_eq _ _ _ h.odd]
    exact miss
  have hh : SquarePart.Fits n 3 (count n 3/2) (rest n 3) :=
    ⟨Nat.prime_three,h.large,(square Nat.prime_three h.large).1,h.fit⟩
  have two := base_two hh h.odd h.two
  exact ⟨z,eq,path,cp,bad,h.fit,late hh h.odd bad,two.1,two.2.1⟩

abbrev Branch (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (P : Focus.Pattern K 3) (hk : 6 ≤ K) (M : ℕ) (S : Type) :=
  Compact e d (Focus.set hk P) M 3 (Focus.Sample.width 3) S

variable (B : Branch e d P hk M S)
def Implements : Prop := B.Tests ∨ B.Paired

theorem rejects (impl : Implements B) (h : Hard P hk M n z) : B.yes n z = false := by
  rcases impl with test|test
  · have g := test n z h.live h.fit
    change B.yes n (Focus.replace P n z) =
      SquarePart.probe n (current K n (Focus.replace P n z)) _ _ at g
    rw [h.fixed] at g
    rw [g]
    apply Bool.eq_false_iff.mpr
    intro yes
    have ok := of_decide_eq_true yes
    have hn : 1<n := by
      by_contra! le
      have u : n=1 := by obtain ⟨x,hx⟩ := h.live.2.1;omega
      subst n
      exact h.miss (by simp)
    apply h.miss
    rw [← pow_mul] at ok
    rw [← show rest n 3*root n 3*root n 3=n-1 by rw [(square Nat.prime_three hn).1];ring]
    exact ok.2
  · have g := test n z h.live h.fit
    rw [h.fixed] at g
    rw [g,withTwo,h.closes]

end BitRace.Frame.Factor.Half.SameWord

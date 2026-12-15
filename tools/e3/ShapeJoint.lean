import tools.e3.ShapeEscape

/-! 新版筛的实际放行路径、缩放单位字和剩余的计时义务。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
open DuoStop.Growing
variable {J : Tail S} {P : OddPlan (NewFront S)}

theorem bound_all (k : ℕ) :
    ∀ d, 1 < d → d ≤ (triple k).size/13 → ¬ d ∣ triple k := by
  have le : (triple k).size/13 ≤ 3^(k+3) := by
    rw [triple_size,gap,pow_add,pow_add]
    omega
  intro d hd small dv
  have cop := avoids k (by omega : 0 < d) (small.trans le)
  exact hd.ne' (by simpa [Nat.Coprime,Nat.gcd_eq_left dv] using cop)

theorem survivor (hP : Installed J P) (b : ℕ) (hx : 0 < x) :
    ∃ k,
         let n := triple k
         b < n.size ∧ 131072 ≤ n.size ∧ Odd n ∧ ¬ n.Prime ∧ x.Coprime n ∧
         (∀ d, 1 < d → d ≤ n.size/13 → ¬ d ∣ n) ∧
         (∃ u s : ℕ, Odd u ∧ n-1=u*2^s ∧ 2^u ≡ 1 [MOD n]) ∧
         (∀ w r s : ℕ, 2 ≤ w → r < 8 → s.Coprime n →
           ∃ i < 2^w,
                      let X := Interval.raw w r i
                      X%64/8=r ∧ X.Coprime n ∧ (X*s).Coprime n ∧ ¬(X*s)^12 ≡ 1 [MOD n]) ∧
         ¬ hit n ∧ quick n = none ∧
         ∃ j, 2 ≤ j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
           (P.plan.tree n).accept z = (J.tree n).accept z ∧
           (P.plan.tree n).time z = (J.tree n).time z + label n.size j + 1 := by
  let k := b+x+131072
  have high : k < 3^k := (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide) _)
  have sz := triple_size k
  have big := (room k).1
  have cap : k ≤ 3^(k+3) := high.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lo : b < (triple k).size ∧ 131072 ≤ (triple k).size ∧
      x ≤ 3^(k+3) ∧ 1024 ≤ 3^(k+3) ∧ Rad ≤ gap k-1 := by unfold Rad;unfold k at *;omega
  have strong := pretends k
  have odd := triple_odd k
  have miss := escapes_test k
  have slow := visits k lo.2.2.2.2
  have gt := Nat.lt_size.mp (show 1 < (triple k).size by omega)
  refine ⟨k,lo.1,lo.2.1,odd,triple_comp k,avoids k hx lo.2.2.1,bound_all k,
    ⟨_,_,strong⟩,fun _ _ _ hw hr hs => words hw hr hs lo.2.2.2.1,miss,slow,?_⟩
  obtain ⟨j,r,le,fee⟩ := fallback hP odd (by omega) miss
  rcases r with ⟨_,bad⟩|⟨hj,_,_⟩
  · exact False.elim (Option.some_ne_none _ (bad.symm.trans slow))
  · rw [ticks,ite_eq_right (by omega : j ≠ 0)] at fee
    exact ⟨j,hj,le,fee⟩

theorem plain (hP : Installed J P) (hn : Odd n) (big : 1 < n)
    (out : quick n = some false) :
    ∀ z : Bits, (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + 2*n.size + 1 := by
  obtain ⟨y,j,_,r,_,eq⟩ := hP.2.2 n hn big
  rcases r with ⟨rfl,b⟩|⟨_,b,_⟩
  · have : y=false := Option.some.inj (b.symm.trans out)
    subst y
    intro z
    simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,outcome,ticks,
      Tree.accept,Tree.time,timed_time,copy_ticks,Bool.false_eq_true,ite_false,and_self]
  · rw [out] at b;contradiction

end BitRace.Replay.Composite.ShapeTest

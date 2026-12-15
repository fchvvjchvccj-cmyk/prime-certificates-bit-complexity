import BitRace.Replay.CompactRace
import BitRace.Replay.EndLinear

/-! 允许底数 2 增加成功字。按同一条实际轨迹付费，只有回退时才执行抽样字的二次判别。 -/

namespace BitRace.Frame.Factor.Half.Compact
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
  (B : Compact e d (Focus.set hk P) M 3 (Focus.Sample.width 3) S)
  (large : 16384 ≤ K) (big : 8*K ≤ M)


open SquarePart.EndSign

def Paired : Prop := ∀ n z, Focus.live (Focus.set hk P) M (Focus.Sample.width 3) n z →
    rest n 3 < root n 3 →
    B.yes n (Focus.replace P n z) =
      withTwo n (current K n (Focus.replace P n z)) (root n 3) (rest n 3)

include large big in
theorem bridge (impl : B.Paired) (path : Focus.live (Focus.set hk P) M (Focus.Sample.width 3) n z)
    (lt : rest n 3<root n 3) :
    B.yes n (Focus.replace P n z) = true ↔
      SquarePart.probe n 2 (root n 3) (rest n 3) = true ∨
      SquarePart.probe n (current K n (Focus.replace P n z)) (root n 3) (rest n 3) = true := by
  have hn := more large big path
  rw [impl _ _ path lt]
  exact together (k:=count n 3/2) ⟨by decide,hn,(square (by decide : Nat.Prime 3) hn).1,lt⟩ path.2.1

theorem pair_safe (impl : B.Paired) (other : B.OtherSafe) :
    (B.engine large big (by decide) (by decide)).Safe := by
  intro n z path yes
  rcases lt_or_ge (rest n 3) (root n 3) with lt|ge
  · have hn := more large big path
    rcases (B.bridge large big impl path lt).mp yes with h|h <;>
      exact SquarePart.sound (by decide : Nat.Prime 3) hn
        (square (by decide : Nat.Prime 3) hn).1 lt h
  · exact other n z path ge yes

theorem pair_rate (impl : B.Paired) (hp : p.Prime) (hb : M ≤ p.size)
    (lt : rest p 3<root p 3) :
    (B.engine large big (by decide) (by decide)).Good p (8*p.size) := by
  have high : 131072 ≤ p.size := by omega
  have wide : 3 ≤ Focus.Sample.width 3 p.size := by
    have := (Focus.Sample.logarithm high).1
    unfold Focus.Sample.width Focus.Sample.amount
    nlinarith
  have qual := grid high
  have free : 2+3 ≤ 5 := by decide
  rw [show 8*p.size=2*p.size*2^2 by ring]
  have g : SquarePart.Fits p 3 (count p 3/2) (rest p 3) :=
    ⟨(by decide : Nat.Prime 3),hp.one_lt,(square (by decide : Nat.Prime 3) hp.one_lt).1,lt⟩
  have data := half_data g
  apply compact _ hp high hb data.1 data.2 _ qual wide free
  intro z path hit
  have len : (Focus.replace P p z).length = Focus.Sample.width 3 p.size := by
    rw [Focus.replace,List.length_append,(P _).property,List.length_drop,path.2.2.1];omega
  obtain ⟨lo,up⟩ := SquarePart.Tiny.clean hp high qual.1 len K
  rw [half_eq g lo up] at hit
  exact (B.bridge large big impl path lt).mpr (Or.inr hit)

theorem pair_frozen [Fintype S] {a c : ℕ} (impl : B.Paired) (other : B.OtherSafe)
    (backup : ∀ p : ℕ, p.Prime → M ≤ p.size → root p 3 ≤ rest p 3 →
      (B.engine large big (by decide) (by decide)).Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Allow (Focus.Sample.fee 3) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Allow (Focus.Sample.fee 3) n c) :
    D3.Frozen := by
  apply Focus.Sample.frozen (B.engine large big (by decide) (by decide)) (by decide) (by decide)
    (by exact show 3≤18 by decide) large big (B.pair_safe large big impl other) _ e2 e3
  intro p hp hb
  rcases lt_or_ge (rest p 3) (root p 3) with l|g
  · intro D len fail
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*p.size ≤ 8*p.size))
      (B.pair_rate large big impl hp hb l D len fail)
  · exact backup _ hp hb g

end BitRace.Frame.Factor.Half.Compact

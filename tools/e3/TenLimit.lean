import tools.e3.TenClock

/-! 由同一条运行树同时核对输出和严格时限，空串独立结算。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full)
open Focus Ternary

variable (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384) (t : ℕ)

theorem threshold : ∃ P, Installed (backend e ext d t) P ∧
    (∀ z, (P.plan.tree input).accept z=false) ∧
    ((∀ z : Bits, z.length ≤ BitRace.budget exponent →
      (P.plan.tree input).time z+1 < CM.V exponent) ↔ t+1 ≤ 5473) := by
  obtain ⟨P,ok,empty,clock⟩ := measured e ext d t
  refine ⟨P,ok,?_,?_⟩
  · intro z
    have odd : Odd input := odd_ones exponent_prime.pos
    have gt : 1 < input := lt_of_lt_of_le (by decide : 1 < 2^1)
      (Nat.lt_size.mp (show 1 < input.size by rw [input,size_ones];decide))
    obtain ⟨_,_,h⟩ := fallback ok odd gt counter.2.2.1
    rw [(h z).1]
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨c,rfl,yes⟩ := (Coin.right (work:=(wheel e ext).work (engine e ext d t) input)
      (answer:=(wheel e ext).answer (engine e ext d t) input) z).mp a
    have big : 131072 ≤ input.size := by rw [input,size_ones];decide
    rw [((wheel e ext).missed (engine e ext d t) (missed e ext) _).1,
      (engine e ext d t).yes_iff big (Coin.length input c)] at yes
    have no : (engine e ext d t).yes input ((Brief.keep 16384).word input [c])=false := by
      simp only [engine,LucasFocus.engine,bench,ite_self]
    exact Bool.false_ne_true (no.symm.trans yes.2)
  · constructor
    · intro h
      have a := h [true] (by decide +kernel)
      rw [clock] at a
      exact (limit _).mp a
    · intro h z _
      cases z with
      | nil => rw [empty,clock_example.2.1];decide
      | cons c tail => rw [clock];exact (limit _).mpr h

theorem additional (extra : ℕ) :
    elapsed 5473 + extra < CM.V exponent ↔ extra ≤ 689352 := by
  rw [clock_example.2.1,elapsed];omega

end BitRace.Replay.Composite.JetGate.TenFrame

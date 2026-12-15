import tools.e3.TenEntry

/-! 明确装入一个计时用后端，在所有首位及后缀上验证整条时钟。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full)
open BitRace.Marked.MontGuard
open Focus Ternary

variable (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384) (t : ℕ)

noncomputable def engine := LucasFocus.engine e ext d (bench e d t) le_rfl

theorem engine_time (c : Bool) :
    (engine e ext d t).steps input [c] = 3080308+1966182*(t+1) := by
  have sz : limbs input.size 16384=10 := by rw [input,size_ones,clock_example.1]
  have no : Early.auto input=false := no_auto (by decide : 2 ≤ exponent)
  simp only [engine,LucasFocus.engine,bench,no,Bool.false_eq_true,ite_false,localTime,sz]
  exact bill c t

theorem allowed : Scout.FilterSize 131072 111546435 := by
  intro p hp dv
  have a := wheel_bound p hp dv
  have : p.size ≤ p := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

noncomputable def wheel := Scout.sieve e ext 111546435 le_rfl (by decide : 8*16384 ≤ 131072) allowed

theorem missed : (wheel e ext).kill input=false :=
  (Scout.sieve_iff e ext _ le_rfl (by decide : 8*16384 ≤ 131072) allowed).mpr counter.2.2.2

noncomputable def backend := Coin.backend (wheel e ext) (engine e ext d t) le_rfl (by decide)

def elapsed (L : ℕ) := 4078778391 + 1966182*L

theorem measured :
    ∃ P, Installed (backend e ext d t) P ∧
      (P.plan.tree input).time [] + 1 = 3884816843 ∧
      ∀ c : Bool, ∀ tail : Bits, (P.plan.tree input).time (c::tail) + 1 = elapsed (t+1) := by
  obtain ⟨P,ok⟩ := insert_guard (backend e ext d t)
  unfold backend at ok
  obtain ⟨a,b⟩ := charged ok (by decide) (missed e ext)
  refine ⟨P,ok,a,fun c tail => ?_⟩
  rw [b,engine_time,elapsed,← add_assoc]

theorem limit (L : ℕ) : elapsed L < CM.V exponent ↔ L ≤ 5473 := by
  rw [clock_example.2.1,elapsed];omega

theorem edges :
    elapsed 5473 + 689353 = CM.V exponent ∧
    elapsed 5474 = CM.V exponent + 1276829 ∧
    elapsed 2500 + 5846148439 = CM.V exponent := by
  rw [clock_example.2.1];decide

end BitRace.Replay.Composite.JetGate.TenFrame

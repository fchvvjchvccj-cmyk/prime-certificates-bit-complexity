import tools.e3.BlockFrame

/-! 固定 h 的线性拒绝器。在后继入口独立安装时确切支付一趟往返。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open BitRace.Frame.Watch
variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} (J : Dispatch.Job e d M A)

def gate (h n : ℕ) := (color ((2^h-1)*n+1)).2

theorem gate_iff : gate h n = true ↔ shape h n := power

abbrev Board (h : ℕ) (A : Type) :=
  Sweep.PC (ObserveState (2^h-1)) (Mont.wide 16384) ⊕ (Unit ⊕ A)

theorem finite [Fintype A] (h : ℕ) :
    Nonempty (Fintype (Board h A)) ∧
    Nonempty (Fintype (Sweep.PC (Bool × ObserveState (2^h-1)) (Mont.wide 16384) ⊕ A)) := by
  classical
  exact ⟨⟨inferInstance⟩,⟨inferInstance⟩⟩

def choose (q : A) (hit : Bool) : Unit ⊕ A := if hit then .inl () else .inr q

def screen (h : ℕ) (hh : 2 ≤ h) (hm : 131072 ≤ M) : Dispatch.Job e d M (Board h A) where
  L := table (act (plain (read (2^h-1) e d))) (exitOn (choose J.q)) (SingleLate.Wheel.back J.L)
  q := .inl (.enter false (initial (2^h-1)))
  yes n z := if gate h n then false else J.yes n z
  steps n z := SingleLate.Wheel.toll n + if gate h n then 0 else J.steps n z
  run n z live := by
    have hb := hm.trans live.1
    have pn := live.2.1.pos
    have fit := fits le_rfl (by omega : 8*16384 ≤ n.size)
    have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : h ≠ 0)
    unfold SingleLate.Wheel.toll
    rw [← Frame.timed_ticks]
    apply run (by omega : 0 < 2^h-1) _ (by omega : n < (2^16384)^limbs n.size 16384)
    unfold gate choose
    cases htest : (color ((2^h-1)*n+1)).2 with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact SingleLate.Wheel.keep (J.run n z live)
    | true =>
      simp only [ite_true,TwoTests.ticks]
      exact .halt rfl

theorem prime (hh : 2 ≤ h) (hm : 131072 ≤ M) (limit : h*h < M)
    (hp : n.Prime) (hb : M ≤ n.size) :
    (screen J h hh hm).yes n z = J.yes n z ∧
    (screen J h hh hm).steps n z = SingleLate.Wheel.toll n + J.steps n z := by
  have no : gate h n ≠ true := fun a => sound hh (limit.trans_le hb) (gate_iff.mp a) hp
  simp only [screen,no,Bool.false_eq_true,ite_false,and_self]

theorem caught (hh : 2 ≤ h) (hm : 131072 ≤ M) (hit : shape h n) (hb : M ≤ n.size) :
    (screen J h hh hm).yes n z = false ∧
    (screen J h hh hm).steps n z = (20*16384+8)*limbs n.size 16384+4 ∧
    (screen J h hh hm).steps n z ≤ 26*n.size ∧
    ((screen J h hh hm).core le_rfl hm).Deadline n 0 := by
  have stop (w : Bits) : (screen J h hh hm).steps n w = SingleLate.Wheel.toll n := by
    simp only [screen,gate_iff.mpr hit,ite_true,add_zero]
  have large := hm.trans hb
  have lin := linear le_rfl (by omega : 8*16384 ≤ n.size)
  refine ⟨by simp only [screen,gate_iff.mpr hit,ite_true],(stop z).trans price,
    (stop z).le.trans lin,?_⟩
  apply ((screen J h hh hm).exact_deadline le_rfl hm hb 0).mpr
  intro w _
  have pre := Dispatch.Job.fixed_share (K:=16384) le_rfl (q:=69) (by decide) large
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have sq : 131072*n.size ≤ n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ large
  have le := (stop w).le.trans lin
  omega

end BitRace.Replay.Composite.Early

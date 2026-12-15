import tools.e3.IntervalTable

/-! 一次模数取出同一后继字，按照实际经过的非空指令片段计费。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half DeepHalf
variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
  {ext : Mont.Ext 16384} {M x n : ℕ} {P : A → Cmd A}
  {s : A} {u v z : Bits}

inductive Trials (P : A → Cmd A) : A → Bits → Bits → Finset ℕ → Prop where
  | done {s u v tree} (r : Runs P s [] u v tree) : Trials P s u v ∅
  | visit {s q u v w d k p T} (run : Segment P s u v q w d (k+1))
      (tail : Trials P q w d T) : Trials P s u v (insert p T)

theorem charge (path : Trials P s u v S) :
    ∃ tree, Runs P s [] u v tree ∧ S.card+1 ≤ tree.time [] := by
  induction path with
  | done r => exact ⟨_,r,by simp only [card_empty,zero_add];exact Tree.time_pos _ _⟩
  | @visit _ _ _ _ _ _ k p T seg _ ih =>
    obtain ⟨tree,r,h⟩ := ih
    exact ⟨_,seg.join r,by rw [timed_time];have := card_insert_le p T;omega⟩

def Serial (J : Dispatch.Job e ext M A) (n : ℕ) (z : Bits) :=
  Trials J.L J.q (stack (Frame.ready e ext (limbs n.size 16384) n (Marked.base z)) []) []
    (cutoff n.size).primesLE

theorem too_long (J : Dispatch.Job e ext M A) (live : Dispatch.reached 16384 M n z)
    (path : Serial J n z) : n.size^2 < J.steps n z := by
  obtain ⟨tree,r,h⟩ := charge path
  have eq := CarryTrap.Clock.unique (J.run n z live) r
  rw [← eq,TwoTests.ticks_time] at h
  have := numerous n.size
  omega

theorem prime_serial (J : Dispatch.Job e ext M A)
    (hm : 131072 ≤ M) (hx : 0 < x) (b c : ℕ) (f : Octant.Target 16384)
    (scan : ∀ n z, Dispatch.reached 16384 M n z → Octant.pick f n z = true →
      x.Coprime n → rest n 3 < root n 3 →
      (∀ p ∈ (cutoff n.size).primesLE, ¬ p ∣ n) → Serial J n z) :
    ∃ n z, b ≤ n.size ∧ ¬ n.Prime ∧ Dispatch.reached 16384 M n z ∧
      Octant.pick f n z = true ∧ n.size^2 < J.steps n z ∧
      ¬ (J.core le_rfl hm).Deadline n c := by
  obtain ⟨n,p,m,sz,h,no⟩ := family hm hx (b+c)
  obtain ⟨z,_,pick,live,fit⟩ := h.chosen f
  have hb := h.trap.big
  have paid := too_long J live (scan n z live pick h.wheel fit (by
    intro q hq
    obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp hq
    exact no q hp.one_lt (le.trans (short hb).1)))
  refine ⟨n,z,by omega,h.trap.comp,live,pick,paid,?_⟩
  intro ok
  have fee := ((J.exact_deadline le_rfl hm live.1 c).mp ok) z live
  have := CM.U_upper n.size
  have := CM.V_le_U n.size
  have := WordScan.width_small (by omega : 256 ≤ n.size)
  have room : 131072*n.size ≤ n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ hb
  omega

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval

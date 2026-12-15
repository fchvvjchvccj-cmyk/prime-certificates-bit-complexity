import tools.e3.ShortRoute
import BitRace.Replay.SameCost
import BitRace.Replay.PeriodMiss

/-! 接入 E3 的无条件区间族。对任意实际改写模式，取同一输入和同一条实发的短字。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}

theorem combine (a : Stress M W n p m) : Challenge n := by
  have hn := a.trap.large
  have two := ((a.fails 2 (by decide) (by decide)).2.2 (n-1) (dvd_refl _)).1
  refine ⟨hn,a.trap.odd,a.trap.fit,by simpa using two,?_⟩
  intro w r s hw hr hs
  obtain ⟨i,hi,_,cp,_,_,_,no,_,_,last,_⟩ := Interval.short_route a.trap hw hr hs
  refine ⟨i,hi,cp,no,?_⟩
  have eq : n-1=rest n 3*root n 3*root n 3 := by rw [(square Nat.prime_three hn).1];ring
  rw [eq,pow_mul]
  exact last

theorem avoid (g : Challenge n) (hb : 131072 ≤ n.size) (pos : 0<h)
    (t : ℕ) : (2^h-1)*n+1≠2^t :=
  fun eq => g.fit.not_ge (Period.no_three hb pos eq).2

theorem paired (hm : 131072 ≤ M) (hx : 0 < W) (b : ℕ) :
    ∃ n p m, b ≤ n.size ∧ Stress M W n p m ∧
      (∀ d, 1 < d → d ≤ 2^(n.size/53) → ¬ d ∣ n) ∧
      Nat.gcd (∏ x ∈ Finset.Icc 1 (ask n.size), x) n = 1 ∧
      ∀ (K : ℕ) (hk : 6 ≤ K) (P : Pattern K 3), ∃ z, Hard P hk M n z := by
  obtain ⟨n,p,m,sz,st,clean⟩ := Interval.family hm hx (b+M)
  exact ⟨n,p,m,by omega,st,clean,(all_units st.trap.big clean).2,fun _ hk P =>
    materialize (combine st) hm (by omega) P hk⟩

end BitRace.Focus.Link

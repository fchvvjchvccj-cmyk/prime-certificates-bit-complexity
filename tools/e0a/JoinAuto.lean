import tools.e0a.JoinShape
import BitRace.Replay.ScoutPort

/-! 使用 E3 原版观察器观察第一次改写的原始列。结构命中免去低阶前筛，未命中零额外往返。 -/

namespace BitRace.Focus.Link
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep Replay
open Marked.MontGuard ShortOrder ShortOrder.Prefix.Reuse
open Frame.Factor.Half Frame.Factor.Half.SameWord
open Replay.Composite Replay.Composite.DuoStop.Growing
variable {M n p m W K w r s b h : ℕ} {z : Bits}
open Early

variable {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    {S : Type} {P : Pattern 16384 3} {hk : 6 ≤ 16384}

set_option exponentiation.threshold 16384 in
def earlyScout (e : Lane 16384 ≃ Column (MulDigit.width 16384)) (d : Mont.Ext 16384)
    (hm : 131072 ≤ M) : Scout e d M Tracker where
  init := none
  read := track e d
  stop := Early.answer
  kill := auto
  report n x big _ := by
    have hn : 1<n := by
      by_contra! lt
      have := (Nat.size_le_size lt).trans Nat.size_one.le
      omega
    have hr := Marked.MontGuard.fits (le_refl 16384) (hm.trans big)
    exact Early.result hn (by omega)
  sound n big ho hit := by
    obtain ⟨j,l,u,s⟩ := (auto_iff ho (hm.trans big)).mp hit
    have := Nat.mul_le_mul u u
    exact Early.sound l (by omega) s

variable (hm : 131072 ≤ M) (B : Branch e d P hk M S)

abbrev mainEngine := machine B le_rfl hm
theorem fitsWord (P : Pattern 16384 3) (hk : 6 ≤ 16384) (hm : 131072 ≤ M) :
    Fits (set hk P) M (Sample.width 3) := cap le_rfl hm _ _

noncomputable def strategy :=
  (earlyScout e d hm).plan (mainEngine hm B) (Sample.regular 3) le_rfl hm (fitsWord P hk hm)

theorem original (st : Stress M W n p m) (impl : Implements B) (h : Hard P hk M n z) :
    let R := (strategy hm B).tree n
    z ∈ R.leaves ∧ R.time z = charge B n z ∧ R.accept z = false := by
  let T := mainEngine hm B
  let D := earlyScout e d hm
  have g := D.book T (Sample.regular 3) le_rfl hm (fitsWord P hk hm)
  have miss : D.kill n=false := (no_bank st).1
  refine ⟨(g.leaf n z).mpr h.live.2.2.1,(D.live_time T (Sample.regular 3)
    le_rfl hm (fitsWord P hk hm) miss h.live).trans ?_,(g.accepts n z h.live.2.2.1).trans ?_⟩
  · rw [show (set hk P).word n z=z from h.fixed]
    rfl
  · rw [(D.missed T miss z).1]
    apply Bool.eq_false_iff.mpr
    intro yes
    have g := ((T.yes_iff h.live.1 h.live.2.2.1).mp yes).2
    change B.yes n (replace P n z)=true at g
    rw [h.fixed,rejects B impl h] at g
    contradiction

theorem backup (a : Escape 367 r n W) (big : M ≤ n.size) (sz : 20*16384 ≤ n.size)
    (len : z.length=Sample.width 3 n.size) :
    let y := replace P n z
    let R := (strategy hm B).tree n
    R.time z = charge B n y ∧ R.accept z = B.yes n y ∧
    Runs B.L (B.go false) [] (stack (Frame.ready e d (limbs n.size 16384)
      n (Marked.base y)) []) [] (TwoTests.ticks (B.steps n y) (B.yes n y)) := by
  have path := passes_all (P:=P) (hk:=hk) a (by decide) le_rfl sz big len
  obtain ⟨t,eq⟩ := a.1.hit
  let T := mainEngine hm B
  let D := earlyScout e d hm
  have g := D.book T (Sample.regular 3) le_rfl hm (fitsWord P hk hm)
  have miss : D.kill n=false := a.2.2.2.2.1
  have room := SameWord.space a.1.big
  refine ⟨D.live_time T (Sample.regular 3) le_rfl hm (fitsWord P hk hm) miss path,
    (g.accepts n z len).trans ?_,Period.restored B le_rfl sz big (by decide) a.2.2.2.1 a.1.odd
    eq len Nat.prime_three (by omega)⟩
  rw [(D.missed T miss z).1,Engine.answer,ite_eq_right (not_lt.mpr big),ite_eq_left a.1.odd,
    Engine.ok,path.2.2.2]
  rfl

theorem cut (big : M ≤ n.size) (ho : Odd n) (hh : 2≤h) (up : h≤361)
    (shape : Early.shape h n) (len : z.length=Sample.width 3 n.size) :
    let R := (strategy hm B).tree n
    R.accept z=false ∧ R.time z=Sample.fee 3 n.size+6*n.size+3+
      Frame.cost 16384 n (Marked.base z)+Scout.trip 16384 n.size :=
  (earlyScout e d hm).stopped (mainEngine hm B) (Sample.regular 3) le_rfl hm (fitsWord P hk hm)
    big ho ((auto_iff ho (hm.trans big)).mpr ⟨_,hh,up,shape⟩) len

end BitRace.Focus.Link

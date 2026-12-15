import tools.e3.TenWrap

/-! 十列门的素数放行和完整拒绝时钟。后继是原位长门槛下的任意合法作业。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Peek
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Full Codec)
open Focus Ternary
open BitRace.Marked.MontGuard

variable {S : Type} (e : Full 16384) (ext : Mont.Ext 16384) {d : Codec 16384}
    (J : LucasFocus.Job d (Brief.keep 16384) 131072 (Sample.width 0) S)

theorem allow_prime {n : ℕ} (hp : n.Prime) (ho : Odd n) (big : 147456 ≤ n.size) (c : Bool) :
    allow n [c] = true := by
  have lo : 10 ≤ limbs n.size 16384 := by unfold limbs;omega
  unfold allow skip
  rcases lo.eq_or_lt with eq|gt
  · have fit : 4*n ≤ (2^16384)^(limbs n.size 16384) :=
      (LucasWatch.fit (by decide : 0 < 16384) hp.pos).2.1
    rw [← eq] at fit
    rw [preserves_prime hp ho fit (marker_bound (by omega : 131072 ≤ n.size) c),Bool.or_true]
  · simp only [gt,decide_true,Bool.true_or]

noncomputable def improved := LucasFocus.engine e ext d (guard J) (by decide : 131072 ≤ 147456)

theorem price (c : Bool) :
    (improved e ext J).steps input [c] = 2785385 ∧ (improved e ext J).yes input [c]=false := by
  have sz : limbs input.size 16384=10 := by rw [input,size_ones,clock_example.1]
  have no : Early.auto input=false := no_auto (by decide : 2 ≤ exponent)
  have drop : allow input [c] = false := by rw [allow,sz,skip,sample_clear];rfl
  simp only [improved,LucasFocus.engine,guard,no,drop,sz,Bool.false_eq_true,ite_false]
  decide +kernel

theorem fits : Scout.FilterSize 147456 111546435 := by
  intro p hp dv
  have a := allowed p hp dv
  omega

noncomputable def sieve := Scout.sieve e ext 111546435 le_rfl (by decide : 8*16384 ≤ 147456) fits

theorem miss_sieve : (sieve e ext).kill input=false :=
  (Scout.sieve_iff e ext _ le_rfl (by decide : 8*16384 ≤ 147456) fits).mpr counter.2.2.2

noncomputable def attached := Coin.backend (sieve e ext) (improved e ext J) le_rfl (by decide)

theorem rejects : ∃ P, Installed (attached e ext J) P ∧
    (∀ z, (P.plan.tree input).accept z=false) ∧
    (P.plan.tree input).time [] + 1 = 3884816843 ∧
    (∀ c : Bool, ∀ tail : Bits, (P.plan.tree input).time (c::tail)+1=4078483468) ∧
    (∀ z, (P.plan.tree input).time z+1 < CM.V exponent) := by
  obtain ⟨P,ok⟩ := insert_guard (attached e ext J)
  unfold attached at ok
  obtain ⟨a,b⟩ := charged ok (by decide) (miss_sieve e ext)
  have cost (c : Bool) (tail : Bits) : (P.plan.tree input).time (c::tail)+1=4078483468 := by
    rw [b,(price e ext J c).1]
  refine ⟨P,ok,?_,a,cost,?_⟩
  · intro z
    have odd : Odd input := odd_ones exponent_prime.pos
    have gt : 1 < input := lt_of_lt_of_le (by decide : 1 < 2^1)
      (Nat.lt_size.mp (show 1 < input.size by rw [input,size_ones];decide))
    obtain ⟨_,_,h⟩ := fallback ok odd gt counter.2.2.1
    rw [(h z).1]
    apply Bool.eq_false_iff.mpr
    intro ans
    obtain ⟨c,rfl,yes⟩ := (Coin.right (work:=(sieve e ext).work (improved e ext J) input)
      (answer:=(sieve e ext).answer (improved e ext J) input) z).mp ans
    have big : 147456 ≤ input.size := by rw [input,size_ones];decide
    rw [((sieve e ext).missed (improved e ext J) (miss_sieve e ext) _).1,
      (improved e ext J).yes_iff big (Coin.length input c)] at yes
    exact Bool.false_ne_true ((price e ext J c).2.symm.trans yes.2)
  · intro z
    cases z with
    | nil => rw [a,clock_example.2.1];decide
    | cons c tail => rw [cost,clock_example.2.1];decide

end BitRace.Replay.Composite.JetGate.TenFrame.Peek

import BitRace.Replay.ScoutPort
import BitRace.CyclicRace

/-! The same-frame scout may be used even when a success
probability of one half is all that is available. -/
namespace BitRace.Focus.Ledger
open Replay Handoff
variable {A S : Type} {P : Plan A} {Q : Plan S} {M p n a c : ℕ} {w fee : ℕ → ℕ}
  {work work' : ℕ → Bits → ℕ} {ans ans' : ℕ → Bits → Bool}

theorem transfer (h : Ledger P w work ans) (g : Ledger Q w work' ans')
    (clock : ∀ z, work p z=work' p z) (answer : ∀ z, ans p z=ans' p z) :
    (P.tree p).Pays p.size ↔ (Q.tree p).Pays p.size := by
  have base : (P.tree p).leaves=(Q.tree p).leaves := by
    ext z
    rw [h.leaf,g.leaf]
  have ok : (P.tree p).good=(Q.tree p).good := by
    rw [Tree.good,Tree.good,base]
    apply Finset.filter_congr
    intro z hz
    have len := (g.leaf p z).mp hz
    rw [h.accepts p z len,answer,g.accepts p z len]
  have cost (z : Bits) (mem : z ∈ (Q.tree p).leaves) :
      (P.tree p).cost z=(Q.tree p).cost z := by
    have len := (g.leaf p z).mp mem
    rw [Tree.cost,Tree.cost,h.time p z len,clock,g.time p z len]
  rw [Tree.Pays,Tree.Pays,Tree.mass,Tree.mass,base,ok]
  have sum : (Q.tree p).leaves.sum (fun z => weight z * ((P.tree p).cost z:ℚ)) =
      (Q.tree p).leaves.sum (fun z => weight z * ((Q.tree p).cost z:ℚ)) :=
    Finset.sum_congr rfl fun z mem => by rw [cost z mem]
  rw [sum]

theorem usable (h : Ledger P w work ans) (sizes : Engine.Lengths w)
    (safe : Honest w ans) (small : Base M w ans)
    (paid : ∀ p : ℕ, p.Prime → M ≤ p.size → (P.tree p).Pays p.size) :
    Valid P.tree := by
  constructor
  · intro q hp
    rcases lt_or_ge q.size M with tiny|large
    · let z := List.replicate (w q.size) false
      have len : z.length=w q.size := List.length_replicate
      exact ⟨z,(h.accepts q z len).trans (small _ hp tiny _ len)⟩
    have rel := paid q hp large
    by_contra! none
    have empty : (P.tree q).good = ∅ := by ext z;simp [Tree.good,none]
    rw [Tree.Pays,Tree.mass,empty,Finset.sum_empty,mul_zero] at rel
    exact rel.not_ge (Finset.sum_nonneg fun z _ => mul_nonneg (EF.weight_pos z).le (Nat.cast_nonneg _))
  · intro q z yes
    have len := (h.leaf q z).mp (Tree.accepted_leaf yes)
    exact ⟨safe q z len ((h.accepts q z len).symm.trans yes),
      (sizes q.size).1.trans_eq len.symm,len.trans_le (sizes q.size).2⟩

theorem assemble [Fintype A] (h : Ledger P w work ans) (sizes : Engine.Lengths w)
    (safe : Honest w ans) (small : Base M w ans)
    (paid : ∀ p : ℕ, p.Prime → M ≤ p.size → (P.tree p).Pays p.size)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → Due w work p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → Due w work n c) : D3.Frozen := by
  have valid := h.usable sizes safe small paid
  obtain ⟨k,e',entry⟩ := Replay.addresses P.start
  let R := P.candidate e' entry valid
  have gen : EF.GeneratorJob R := by
    refine ⟨M,fun b hb => (P.generator_iff e' entry valid b).mpr ?_⟩
    intro q hp eq
    subst b
    exact paid q hp hb
  have prime : E2 R.M a :=
    ⟨M,fun q hp big z _ _ => h.bound (e2 q hp big) z⟩
  have nonprime : E3 R.M c :=
    ⟨M,fun q hn big z _ => h.bound (e3 q hn big) z⟩
  apply frozen_of_E2_E3_F R (T := P.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) prime nonprime
  obtain ⟨i,g⟩ := gen
  refine ⟨i,fun q hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff R.M q.size).mp
    ((EF.generateAt_iff R q.size).mp (g q.size hs)) q hp rfl).le

end BitRace.Focus.Ledger


/-! Preserve the exact, success-weighted retry result on every
large prime. The composite clock is needed only on a miss. -/
namespace BitRace.Focus.Scout
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M p n c : ℕ} {Q S : Type}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
  (hk : 16384 ≤ K) (hm : 8*K ≤ M)

theorem transfer (hp : p.Prime) (big : M ≤ p.size) :
    ((D.plan T (Sample.regular 0) hk hm (Brief.fits hk hm)).tree p).Pays p.size ↔
      ((Sample.plan T hk hm (Brief.fits hk hm)).tree p).Pays p.size := by
  have r := Sample.schedule T hk hm (Brief.fits hk hm)
  have old : Ledger (Sample.plan T hk hm (Brief.fits hk hm)) (Sample.width 0)
      (fun n z => Sample.fee 0 n.size+T.work n z) T.answer :=
    ⟨r.leaf,r.time,r.accepts⟩
  apply Ledger.transfer (D.book T (Sample.regular 0) hk hm (Brief.fits hk hm)) old
  · intro z
    rw [cost,(D.keeps T hp big z).2]
  · exact fun z => (D.keeps T hp big z).1

theorem charged (hp : p.Prime) (big : M ≤ p.size)
    (finish : Brief.All T p) (cap : Brief.Cap T p (16*p.size^2/25)) :
    ((D.plan T (Sample.regular 0) hk hm (Brief.fits hk hm)).tree p).Pays p.size :=
  (D.transfer T hk hm hp big).mpr (Brief.generator T hk hm hp big finish cap)

include hk hm in
theorem guarded [Fintype Q] [Fintype S] (ok : T.Safe)
    (accept : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.All T p)
    (prime : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (fallback : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → D.kill n=false → T.Due (Sample.fee 0) n c) :
    D3.Frozen := by
  have rent := Sample.rent (C:=0) (by decide) hk hm
  apply (D.book T (Sample.regular 0) hk hm (Brief.fits hk hm)).assemble
    (a:=0) (c:=c) (Sample.lengths (by decide)) (D.safe T ok) (D.base T)
  · exact fun p hp big => D.charged T hk hm hp big (accept p hp big) (prime p hp big)
  · exact fun p hp big => D.due T rent big fun _ =>
      Brief.due T hk hm big (prime p hp big)
  · exact fun n no big => D.due T rent big (fallback n no big)

include hk hm in
theorem shift [Fintype Q] [Fintype S] (ans : PowerClass.Shift.Answer T)
    (prime : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (fallback : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → D.kill n=false → T.Due (Sample.fee 0) n c) :
    D3.Frozen := by
  apply D.guarded T hk hm _ _ prime fallback
  · exact fun n z hit yes => PowerClass.Shift.sound ((ans n z hit).mp yes)
  · exact fun p hp big => PowerClass.Shift.all_prime T ans hp (by omega)

end BitRace.Focus.Scout

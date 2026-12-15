import BitRace.PrefixOrder
import BitRace.Replay.MarkedGuard

/-! Prefix order, fixed low bits and the full race cost. -/
namespace BitRace.Marked.Core

open WordScan Replay ShortOrder Handoff
variable {S : Type} (B : Core S)

/-- The factor list need not be independent of the choice word. -/
def Implements (auth : ℕ → Bool) (n : ℕ) :=
  ∃ s : ZMod n, (n.Prime → s ≠ 0) ∧ ∀ z : Bits, z.length = width n.size →
    ∃ (e : ℕ) (l : List ℕ) (keep : Bool),
      let a := ((base z : ZMod n)*s).val
      0 < e ∧ e ≤ 2^height n.size ∧ (n.Prime → Prefix.Covers n auth l) ∧
      (n.Prime → keep = screen n a e) ∧ B.yes n z = (keep && (Prefix.test auth n a l).yes)

theorem rate {auth : ℕ → Bool} {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (h : B.Implements auth p) : 2 * (p.size : ℚ) * (1 - (B.tree p).mass) < 1 := by
  obtain ⟨s,hn,h⟩ := h
  have hs := hn hp
  have : Fact p.Prime := ⟨hp⟩
  let D := (B.tree p).bad
  have len (z) (hz : z ∈ D) := (B.leaf p z).mp (Finset.mem_filter.mp hz).1
  have low (z) (hz : z ∈ D) : orderOf ((base z : ZMod p)*s) ≤ 2^height p.size := by
    have lz := len z hz
    obtain ⟨e,l,_,ep,le,sp,kept,ans⟩ := h z lz
    obtain ⟨u,sp',ub,pr⟩ := sp hp
    have pos : 0 < base z := lt_of_lt_of_le (by positivity) (interval z).1
    have lt : base z < p := by
      have up := (interval z).2
      rw [lz] at up
      have := square_fits (n := p) (by omega)
      nlinarith
    by_contra! strong
    let a := ((base z : ZMod p)*s).val
    have nz : (base z : ZMod p) ≠ 0 := fun hh =>
      Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have ap : 0 < a := Nat.pos_of_ne_zero fun h0 =>
      mul_ne_zero nz hs ((ZMod.val_eq_zero _).mp h0)
    have small : a < p := ZMod.val_lt _
    have ord : 2^height p.size < orderOf (a : ZMod p) := by
      unfold a
      rwa [ZMod.natCast_zmod_val]
    have accept := Prefix.complete hp sp' pr ub ap small ord
    have keep := screen_pass hp.one_lt ep le ord
    rw [kept hp, keep, accept] at ans
    exact (Finset.mem_filter.mp hz).2 ((B.spec p z lz).2.trans ans)
  have count := scaled_rare hp hb s hs len low
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem pay_F {auth : ℕ → Bool} {a m : ℕ} (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (h : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Implements auth p) :
    ∀ b ≥ m, GenerateAll B.tree b := by
  intro b hb p hp hs
  subst b
  apply OrderSample.pays_of_rare (a := a) (by omega) _ _ (B.rate hp (by omega) (h p hp hb))
  · exact fun z hz => ((B.leaf p z).mp hz).trans_le (width_small (by omega))
  · intro z hz
    have len := (B.leaf p z).mp hz
    rw [(B.clocks p z len).1]
    exact e2 p hp hb z len

theorem frozen [Fintype S] {auth : ℕ → Bool} {a c m : ℕ} (hm : 131072 + 2*a ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (n.Prime → ∃ z : Bits, z.length = width n.size ∧ B.yes n z = true) ∧
      (∀ z : Bits, z.length = width n.size → B.yes n z = true → n.Prime))
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (spec : ∀ n : ℕ, m ≤ n.size → B.Implements auth n)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  have gen := B.pay_F hm e2 (fun p _ hs => spec p hs)
  have hc : Valid B.tree := by
    constructor
    · intro p hp
      by_cases tiny : p.size < m
      · obtain ⟨z,hz,yes⟩ := (small p tiny).1 hp
        exact ⟨z,(B.spec p z hz).2.trans yes⟩
      · exact Tree.success_of_credit (((B.tree p).pays_iff_credit _).mp
          (gen _ (by omega : m ≤ p.size) p hp rfl))
    · intro n z yes
      have hz := (B.leaf n z).mp (Tree.accepted_leaf yes)
      have ok := (B.spec n z hz).2.symm.trans yes
      refine ⟨?_,(width_pos n.size).trans_eq hz.symm,
        hz.trans_le (Nat.le_of_succ_le (width_budget n.size))⟩
      rcases lt_or_ge n.size m with tiny | large
      · exact (small n tiny).2 z hz ok
      · obtain ⟨_,_,use⟩ := spec n large
        obtain ⟨_,_,_,_,_,_,_,eq⟩ := use z hz
        exact Prefix.sound safe (Bool.and_eq_true_iff.mp (eq.symm.trans ok)).2
  obtain ⟨k,e,entry⟩ := Replay.addresses B.plan.start
  let P := B.plan.candidate e entry hc
  have hf : EF.GeneratorJob P := ⟨m, fun b hb => (B.plan.generator_iff e entry hc b).mpr
    (gen b hb)⟩
  have he : E2 P.M a := ⟨m, fun p hp hs => (B.deadline_iff p a).mp (e2 p hp hs)⟩
  have hn : E3 P.M c := by
    refine ⟨m, fun n np hs w _ => ?_⟩
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le (e3 n np hs z len))
  apply frozen_of_E2_E3_F P (T := B.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) he hn
  obtain ⟨i,h⟩ := hf
  refine ⟨i, fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff P.M p.size).mp
    ((EF.generateAt_iff P p.size).mp (h p.size hs)) p hp rfl).le

end BitRace.Marked.Core

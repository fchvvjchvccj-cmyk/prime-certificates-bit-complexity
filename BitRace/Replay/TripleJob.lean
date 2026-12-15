import BitRace.Replay.TripleWords
import BitRace.ReuseOrder

/-! 在既有五次低阶前筛、复位帧、一字抽样器上，仅要求覆盖更高阶的全部字。
    重试与固定误差归约沿用 R0011。所需的认证和取因子程序须在后继中实现。 -/

namespace BitRace.Dispatch

open Replay ShortOrder ShortOrder.Triples

theorem marked : Alphabet Marked.base := by
  refine ⟨Marked.injective,fun z => ⟨?_,(Marked.interval z).2⟩⟩
  exact lt_of_lt_of_le (by positivity) (Marked.interval z).1

def great (K p : ℕ) (z : Bits) :=
  2^target p.size 4 < orderOf ((Marked.base z : ZMod p)*scale K p)

variable {K M p : ℕ}

theorem great_high {z : Bits} (h : great K p z) : high K p z := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by unfold height target; omega : height p.size ≤ target p.size 4)) h

theorem great_reaches {z : Bits} (hp : p.Prime) (hs : 131072 ≤ p.size)
    (big : M ≤ p.size) (len : z.length = WordScan.width p.size)
    (good : great K p z) : reached K M p z :=
  high_reaches hp hs big len (great_high good)

theorem exists_great (K : ℕ) (hp : p.Prime) (hs : 131072 ≤ p.size) (big : M ≤ p.size) :
    ∃ z, reached K M p z ∧ great K p z := by
  obtain ⟨z,len,ord⟩ := marked.exists_large hp (scale_ne hp (by omega) K) hs (ordinary (by omega))
  exact ⟨z,great_reaches hp hs big len ord,ord⟩

namespace Job
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Handoff

variable {Q : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S)

def CoversThree :=
  ∀ (p : ℕ) (z : Bits), p.Prime → reached K M p z → great K p z → J.yes p z = true

theorem of_original (h : J.Covers) : J.CoversThree :=
  fun p z hp hz emin => h p z hp hz (great_high emin)

theorem three_rare (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hp : p.Prime) (big : M ≤ p.size) (ok : J.CoversThree) :
    2 * (p.size : ℚ) * (1 - ((J.core hk hm).tree p).mass) < 1 := by
  let C := J.core hk hm
  let D := (C.tree p).bad
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (Finset.mem_filter.mp hz).1
  have bad (z) (hz : z ∈ D) : orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^target p.size 4 := by
    by_contra! strong
    have atz := great_reaches (K := K) hp (by omega) big (len z hz) strong
    have yes := (J.core_yes hk hm big (len z hz)).mpr ⟨atz,ok p z hp atz strong⟩
    exact (Finset.mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans yes)
  have count := marked.large_bad hp (scale_ne hp (by omega) K) (by omega) (ordinary (by omega)) len bad
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem three_generator {Q c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*c ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K)
    (cover : J.CoversThree)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p c) :
    ∀ b ≥ M, GenerateAll (J.core hk (by omega)).tree b := by
  intro b hb p hp hs
  subst b
  have m : 8*K ≤ M := by omega
  let C := J.core hk m
  apply OrderSample.pays_of_rare (a := c) (by omega) _ _ (J.three_rare hk m hp hb cover)
  · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
  · intro z hz
    have len := (C.leaf p z).mp hz
    rw [(C.clocks p z len).1]
    exact J.charge hk m hq fits hb (e2 p hp hb) z len

theorem three_frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K) (good : J.CoversThree) (safe : J.Safe)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Allow Q n c) : D3.Frozen := by
  have m : 8*K ≤ M := by omega
  let B := J.core hk m
  have gen := J.three_generator hk hm hq fits good e2
  have hc : Valid B.tree := by
    constructor
    · intro p hp
      by_cases tiny : p.size < M
      · let z := List.replicate (WordScan.width p.size) false
        have len : z.length = WordScan.width p.size := List.length_replicate
        refine ⟨z,(B.spec p z len).2.trans ?_⟩
        change J.answer p z = true
        rw [answer,ite_eq_left tiny,decide_eq_true hp]
      · exact Tree.success_of_credit (((B.tree p).pays_iff_credit _).mp
          (gen _ (by omega : M ≤ p.size) p hp rfl))
    · intro n z yes
      have hz := (B.leaf n z).mp (Tree.accepted_leaf yes)
      have ok := (B.spec n z hz).2.symm.trans yes
      refine ⟨?_,(WordScan.width_pos n.size).trans_eq hz.symm,
        hz.trans_le (Nat.le_of_succ_le (WordScan.width_budget n.size))⟩
      rcases lt_or_ge n.size M with tiny | large
      · change J.answer n z = true at ok
        rw [answer,ite_eq_left tiny] at ok
        exact of_decide_eq_true ok
      · obtain ⟨live,yes'⟩ := (J.core_yes hk m large hz).mp ok
        exact safe n z live yes'
  obtain ⟨k,e',entry⟩ := Replay.addresses B.plan.start
  let P := B.plan.candidate e' entry hc
  have hf : EF.GeneratorJob P := ⟨M, fun b hb => (B.plan.generator_iff e' entry hc b).mpr
    (gen b hb)⟩
  have he : E2 P.M a := ⟨M, fun p hp hs => (B.deadline_iff p a).mp
    (J.charge hk m hq fits hs (e2 p hp hs))⟩
  have hn : E3 P.M c := by
    refine ⟨M,fun n np hs w _ => ?_⟩
    obtain ⟨z,hz,le⟩ := (B.tree n).dominated w
    have len := (B.leaf n z).mp hz
    have time := J.charge hk m hq fits hs (e3 n np hs) z len
    exact (Nat.succ_le_succ le).trans (((B.clocks n z len).1).trans_le time)
  apply frozen_of_E2_E3_F P (T := B.tree) (c := 0) (fun _ _ => ⟨rfl,rfl⟩) he hn
  obtain ⟨i,h⟩ := hf
  refine ⟨i,fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff P.M p.size).mp
    ((EF.generateAt_iff P p.size).mp (h p.size hs)) p hp rfl).le

theorem three_margin [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K) (good : J.CoversThree) (safe : J.Safe)
    (time : ∀ n : ℕ, M ≤ n.size → J.Slope Q n) : D3.Frozen := by
  apply J.three_frozen (Q := Q) (a := 0) (c := 0) hk (by omega) hq fits good safe
  · exact fun p _ hs => J.of_slope (by omega) (time p hs)
  · exact fun n _ hs => J.of_slope (by omega) (time n hs)

/-- 保留原始交错帧、守卫、起点和 15/23 的预算，仅调整必须成功的字集。 -/
theorem block_triples {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} [Fintype S] (J : Job e d M S)
    (hm : 131072 ≤ M) (good : J.CoversThree) (safe : J.Safe)
    (time : ∀ n z, reached 16384 M n z → 23 * J.steps n z ≤ 15*n.size^2) :
    D3.Frozen := by
  apply J.three_margin (Q := 69) le_rfl (by omega) (by decide) (by decide) good safe
  intro n _ z live
  have := time n z live
  omega

end Job
end BitRace.Dispatch

namespace BitRace.ShortOrder.Prefix.Reuse

open Dispatch EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep
open Marked.MontGuard

variable {K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S) {auth : ℕ → Bool}

def Partial (auth : ℕ → Bool) : Prop :=
  ∀ n z, reached K M n z → ∃ l,
    (n.Prime → ∃ u, Split n u l ∧ u ≤ 2^(n.size/4) ∧ ∀ q ∈ l, q=2 ∨ auth q = true) ∧
    J.yes n z = (test auth n (decode n ((2^K)^limbs n.size K) (Marked.base z)) l).yes

theorem partial_safe (ok : ∀ q, auth q = true → Nat.Prime q)
    (h : Partial J auth) : J.Safe := by
  intro n z live yes
  obtain ⟨_,_,ans⟩ := h n z live
  exact sound ok (ans.symm.trans yes)

theorem partial_covers (hm : 131072 ≤ M) (h : Partial J auth) : J.CoversThree := by
  intro p z hp live strong
  obtain ⟨l,cover,ans⟩ := h p z live
  obtain ⟨u,sp,ub,pr⟩ := cover hp
  have : Fact p.Prime := ⟨hp⟩
  have big := hm.trans live.1
  obtain ⟨pos,lt⟩ := Frame.raw_base (n := p) (by omega) live.2.2.1
  let g := decode p ((2^K)^limbs p.size K) (Marked.base z)
  have nz : (Marked.base z : ZMod p) ≠ 0 := fun eq =>
    Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have pg : 0 < g := Nat.pos_of_ne_zero fun ge =>
    mul_ne_zero nz (scale_ne hp (by omega) K) ((ZMod.val_eq_zero _).mp ge)
  have hg : 2^((p.size+1)/2+p.size/4) < orderOf (g : ZMod p) := by
    rw [show g = ((Marked.base z : ZMod p)*scale K p).val from rfl, ZMod.natCast_zmod_val]
    exact strong
  exact ans.trans (complete hp sp pr ub pg (ZMod.val_lt _) hg)

theorem partial_block {e : Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} [Fintype S] (J : Job e d M S)
    (hm : 131072 ≤ M) (ok : ∀ q, auth q = true → Nat.Prime q)
    (impl : Partial J auth)
    (time : ∀ n z, reached 16384 M n z → 23 * J.steps n z ≤ 15*n.size^2) :
    D3.Frozen :=
  J.block_triples hm (partial_covers J hm impl) (partial_safe J ok impl) time

end BitRace.ShortOrder.Prefix.Reuse

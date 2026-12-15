import BitRace.Replay.SignedCoverage
import BitRace.Replay.TripleLimit

/-! 正负根后继允许更大的未知余因子。沿用原抽样机并计入全部重试。 -/
namespace BitRace.ShortOrder.Triples

open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Prefix.Shift

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S) {auth : ℕ → Bool} {j : ℕ → ℕ}

/-- 这是数学上的指数条件，取得因子表的时间另算。 -/
def Rate (j : ℕ → ℕ) (p : ℕ) :=
  ∀ c : ZMod p, c ≠ 0 → ∀ D : Finset Bits,
    (∀ z ∈ D, z.length = WordScan.width p.size) →
    (∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤ 2^top p.size (j p.size)) →
    2*p.size*D.card < 2^WordScan.width p.size

theorem rate_quarter (hp : p.Prime) (hb : 131072 ≤ p.size) :
    Rate (fun b => b/4) p := by
  intro c hc D len bad
  exact scaled_words hp (by omega) hc (by
    rw [pow_add]
    exact (tau_thirteen _).trans (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans (Nat.lt_size_self p).le))) (room131072 hb) len bad

theorem rate_near {r : ℕ} (hr : 2 ≤ r) (hp : p.Prime) (hb : start r ≤ p.size) :
    Rate (fun b => residual b r) p := fun _ hc _ len bad => near_full hr hp hb hc len bad

def Implements (auth : ℕ → Bool) (j : ℕ → ℕ) (n : ℕ) :=
  ∀ z, reached K M n z → ∃ u s l,
    (n.Prime → Cover auth n (j n.size) u s l) ∧
    J.yes n z = check auth n (value n (scale K n) z) u s l

theorem safe (ok : ∀ q, auth q = true → Nat.Prime q)
    (spec : ∀ n : ℕ, M ≤ n.size → Implements J auth j n) : J.Safe := by
  intro n z hit yes
  obtain ⟨_,_,_,_,eq⟩ := spec n hit.1 z hit
  exact Prefix.Shift.sound ok (eq.symm.trans yes)

theorem success (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (ratio : Rate j p) (spec : Implements J auth j p) :
    2*(p.size:ℚ)*(1-((J.core hk hm).tree p).mass) < 1 := by
  let t := (J.core hk hm).tree p
  let D := t.bad
  have len (z) (hz : z ∈ D) := ((J.core hk hm).leaf p z).mp (Finset.mem_filter.mp hz).1
  have hb : 2048 ≤ p.size := by omega
  have hc := scale_ne hp hb K
  have low (z) (hz : z ∈ D) :
      orderOf ((Marked.base z : ZMod p)*scale K p) ≤ 2^top p.size (j p.size) := by
    by_contra! high
    have : Fact p.Prime := ⟨hp⟩
    have hit : reached K M p z := by
      refine ⟨big,Job.no_even_prime hp hb,len z hz,Bool.eq_false_iff.mpr ?_⟩
      intro h
      have dv := (Frame.rejects_exactly hp hb (len z hz)).mp h
      rw [Marked.MontGuard.decode,ZMod.natCast_zmod_val] at dv
      have lim : 12 ≤ 2^top p.size (j p.size) :=
        (show 12 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by unfold top;omega))
      exact high.not_ge ((Nat.le_of_dvd (by decide : 0 < 12) dv).trans lim)
    obtain ⟨u,s,l,cover,eq⟩ := spec z hit
    have accept := eq.trans (good hp hb hc (len z hz) high (cover hp))
    have core := (J.core_yes hk hm big (len z hz)).mpr ⟨hit,accept⟩
    exact (Finset.mem_filter.mp hz).2 ((((J.core hk hm).spec p z (len z hz)).2).trans core)
  have count := ratio _ hc D len low
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem generator {a : ℕ} (hk : 16384 ≤ K) (hm : 8*K+2*a ≤ M)
    (ratio : ∀ p : ℕ, p.Prime → M ≤ p.size → Rate j p)
    (impl : ∀ p : ℕ, p.Prime → M ≤ p.size → Implements J auth j p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, GenerateAll (J.core hk (by omega)).tree b := by
  intro b hb p hp hs
  subst b
  have m : 8*K ≤ M := by omega
  let C := J.core hk m
  have risk := success J hk m hp hb (ratio p hp hb) (impl p hp hb)
  apply OrderSample.pays_of_rare (a := a) (by omega) _ _ risk
  · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
  · intro z hz
    have len := (C.leaf p z).mp hz
    rw [(C.clocks p z len).1]
    exact (J.exact_deadline hk m hb a).mpr (e2 p hp hb) z len

theorem frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K+2*a ≤ M)
    (ok : ∀ q, auth q = true → Nat.Prime q)
    (ratio : ∀ p : ℕ, p.Prime → M ≤ p.size → Rate j p)
    (impl : ∀ n : ℕ, M ≤ n.size → Implements J auth j n)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : D3.Frozen := by
  have m : 8*K ≤ M := by omega
  exact J.assemble (a := a) (c := c) hk m (safe J ok impl) (generator J hk hm ratio (fun p _ => impl p) e2)
    (fun p hp hs => (J.exact_deadline hk m hs a).mpr (e2 p hp hs))
    (fun n hn hs => (J.exact_deadline hk m hs c).mpr (e3 n hn hs))

theorem quarter_frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K+2*a ≤ M)
    (ok : ∀ q, auth q = true → Nat.Prime q)
    (impl : ∀ n : ℕ, M ≤ n.size → Implements J auth (fun b => b/4) n)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : D3.Frozen :=
  frozen J hk hm ok (fun p hp hs => rate_quarter hp (by omega)) impl e2 e3

end BitRace.ShortOrder.Triples

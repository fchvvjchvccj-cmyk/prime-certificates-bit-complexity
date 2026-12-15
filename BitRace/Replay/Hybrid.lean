import BitRace.Replay.EighthPrice

/-! 逐素数使用同一后继的三种收益证据。证明者可以局部选证法，
    运行中的程序不可根据输入长度更换控制表。 -/

namespace BitRace.Dispatch.Job.Hybrid

open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont
open Frame.Eighth Finset

variable {K M p n : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (J : Job e d M S)

def Rare (hk : 16384 ≤ K) (hm : 8*K ≤ M) (p : ℕ) :=
  2*(p.size:ℚ)*(1-((J.core hk hm).tree p).mass)<1

def Local (hk : 16384 ≤ K) (hm : 8*K ≤ M) (p : ℕ) : Prop :=
  Rare J hk hm p ∨
  (J.Frequent hk hm 9 p ∧ ∃ D, D ⊆ ((J.core hk hm).tree p).leaves ∧
      4096*D.sum weight ≤ 1 ∧ Tolerant.Bounds J p D) ∨
  (∃ i D, D ⊆ ((J.core hk hm).tree p).leaves ∧ Few p D ∧ Hits J p i D ∧ Prices J p D)

theorem generate (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime)
    (big : M ≤ p.size) (time : J.Remaining p 0) (ok : Local J hk hm p) :
    ((J.core hk hm).tree p).Pays p.size := by
  rcases ok with rare|⟨frac,D,sub,few,cheap⟩|⟨i,D,sub,few,hit,cheap⟩
  · let C := J.core hk hm
    have due := (J.exact_deadline hk hm big 0).mpr time
    apply OrderSample.pays_of_rare (a := 0) (by omega) _ _ rare
    · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
    · intro z hz
      have len := (C.leaf p z).mp hz
      rw [(C.clocks p z len).1]
      exact due z len
  · exact Tolerant.pays J hk hm hp big time frac sub few cheap
  · exact Frame.Eighth.pays J hk hm hp big time sub few hit cheap

theorem block [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : J.Safe) (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p 0)
    {c : ℕ} (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c)
    (ok : ∀ p : ℕ, p.Prime → M ≤ p.size → Local J hk hm p) : D3.Frozen := by
  refine J.assemble (a := 0) (c := c) hk hm safe ?_
    (fun p hp hb => (J.exact_deadline hk hm hb 0).mpr (e2 p hp hb))
    (fun n hn hb => (J.exact_deadline hk hm hb c).mpr (e3 n hn hb))
  intro b hb p hp hs
  subst b
  exact generate J hk hm hp hb (e2 p hp hb) (ok p hp hb)

variable {c : Fin 8 ≃ Column 3} (tag : Front d c) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (i : Fin 8)

theorem gated_time (big : M ≤ n.size) {extra : ℕ} :
    (gate J tag hk hm i).Remaining n extra ↔
      ∀ z, reached K M n z → keep i z = true →
      fixed K n.size + (J.steps n z+8) + 1 ≤ CM.V n.size + extra + WordScan.width n.size := by
  constructor
  · intro paid z live hold
    simpa only [gate,Frame.Eighth.charge,hold,↓reduceIte] using paid z live
  · intro paid z live
    by_cases hold : keep i z = true
    · simpa only [gate,Frame.Eighth.charge,hold,↓reduceIte] using paid z live hold
    have pre := fixed_share hk (by omega : 236*69 ≤ K) (hm.trans big)
    have bound := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
    have low : 2048^2 ≤ n.size^2 := Nat.pow_le_pow_left (by omega) _
    simp [gate,Frame.Eighth.charge,hold]
    omega

/-- 核验时限只落在实际放行的字上。可能永远跑不到的旧后继路径只作计数参照。 -/
theorem gated_block [Fintype S] (tag : Front d c) (safe : J.Safe)
    (ok : ∀ p : ℕ, p.Prime → M ≤ p.size → Rare J hk hm p)
    (time : ∀ n z, reached K M n z → keep i z = true →
      fixed K n.size + (J.steps n z+8) + 1 ≤ CM.V n.size + WordScan.width n.size)
    (fast : ∀ p z, Nat.Prime p → reached K M p z → keep i z = true → J.yes p z = true →
      20*(J.steps p z + 8) ≤ 11*p.size^2) : D3.Frozen := by
  let G := gate J tag hk hm i
  have paid (n : ℕ) (big : M ≤ n.size) : G.Remaining n 0 :=
    (gated_time J tag hk hm i big).mpr (time n)
  refine G.assemble (a := 0) (c := 0) hk hm (Frame.Eighth.safe J tag hk hm i safe) ?_
    (fun p _ hb => (G.exact_deadline hk hm hb 0).mpr (paid p hb))
    (fun n _ hb => (G.exact_deadline hk hm hb 0).mpr (paid n hb))
  intro b hb p hp hs
  subst b
  exact gated J tag hk hm i hp hb (paid p hb) (ok p hp hb) (fun z => fast p z hp)

end BitRace.Dispatch.Job.Hybrid

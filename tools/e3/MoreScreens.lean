import tools.e3.SemiprimeBill

/-! 有限轮筛与额外的模多项式等式。非零条件必须在大素因子上核对。 -/
namespace BitRace.Replay.Composite.Semiprime

open Finset Polynomial LiveReuse
open Classical
noncomputable section

variable {m n p q W : ℕ}

/-- 只查看 n 对固定 W 的余数且不误拒大素数的表，不会拦下与 W 互素的 n。 -/
theorem wheel (hw : 0 < W) (hn : n.Coprime W) (b : ℕ) (stop : ℕ → Bool)
    (safe : ∀ a : ℕ, a.Prime → b ≤ a.size → stop (a%W) = false) :
    stop (n%W) = false := by
  obtain ⟨a,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq (2^b) hw.ne' hn
  rw [← (show a%W = n%W from he)]
  exact safe a hp (Nat.lt_size.mpr hl.le).le

theorem Pair.inj (h : Pair m n p q) :
    Set.InjOn (fun z => (value n z : ZMod p)) ↑(words n) := by
  intro x hx y hy eq
  have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have ht := (h.side.rep x).trans ((ha.mul_right (radix n)).trans (h.side.rep y).symm)
  exact Marked.injective (ht.eq_of_lt_of_lt (h.side.raw_lt hx) (h.side.raw_lt hy))

/-- 只有原始标记字是 q 的倍数时才可能是非单位。 -/
theorem Pair.few_nonunits (h : Pair m n p q) :
    ((words n).filter (fun z => ¬ (Marked.base z).Coprime n)).card ≤ count n/q+1 := by
  have zero (z : Bits) (hz : z ∈ words n) (bad : ¬ (Marked.base z).Coprime n) :
      (value n z : ZMod q) = 0 := by
    have hb := h.big
    have hm := h.start
    have ht := Frame.raw_base (by omega : 2048 ≤ n.size) (mem_words.mp hz)
    have hp := (h.large.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1
      (h.side.raw_lt hz))).symm
    have hq : q ∣ Marked.base z := by
      by_contra hv
      apply bad
      rw [h.eq,Nat.coprime_mul_iff_right]
      exact ⟨hp,(h.small.coprime_iff_not_dvd.mpr hv).symm⟩
    have hr : (radix n).Coprime q := Nat.Coprime.of_dvd_right
      (show q ∣ n by rw [h.eq]; exact dvd_mul_left _ _) h.radix_unit
    have hu := (h.raw z).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (hr.symm.dvd_of_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp hu))
  rw [← card_range (count n/q+1)]
  apply card_le_card_of_injOn (fun z => index n z/q)
  · intro z hz
    obtain ⟨hl,hu⟩ := interval (mem_words.mp (mem_filter.mp hz).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by unfold index; omega)))
  · intro x hx y hy eq
    obtain ⟨xl,xn⟩ := mem_filter.mp hx
    obtain ⟨yl,yn⟩ := mem_filter.mp hy
    exact h.unique (mem_words.mp xl) (mem_words.mp yl)
      ((zero x xl xn).trans (zero y yl yn).symm) eq

theorem Pair.sharp (h : Pair m n p q) :
    (skipped m n).card ≤ 12 + (count n/q+1) := by
  let B := (words n).filter (fun z => ¬ (Marked.base z).Coprime n)
  have hs : skipped m n ⊆ escaped m n ∪ B := by
    intro z hz
    obtain ⟨hw,hn⟩ := mem_filter.mp hz
    by_cases hb : Bad m n z
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨hw,fun hr => hn ⟨hb,hr,?_⟩⟩))
      have ha : Marked.base z ≡ value n z * radix n [MOD n] :=
        Marked.MontGuard.represented h.odd.pos h.radix_unit
      have hc : (value n z * radix n).Coprime n := ha.gcd_eq.symm.trans hr.gcd_eq_one
      exact (Nat.coprime_mul_iff_left.mp hc).1
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hw,hb⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add h.exact.2 h.few_nonunits))

def hits (n : ℕ) (F : Finset (ZMod p)[X]) :=
  (words n).filter (fun z => ∃ f ∈ F, f.eval (value n z : ZMod p) = 0)

theorem Pair.screens (h : Pair m n p q) (F : Finset (ZMod p)[X]) (ok : ∀ f ∈ F, f ≠ 0) :
    (hits n F).card ≤ ∑ f ∈ F, f.natDegree := by
  have : Fact p.Prime := ⟨h.large⟩
  let roots := fun f : (ZMod p)[X] => f.roots.toFinset
  have size : (F.biUnion roots).card ≤ ∑ f ∈ F, f.natDegree := by
    apply (card_biUnion_le ..).trans
    exact sum_le_sum fun f _ => f.roots.toFinset_card_le.trans (card_roots' f)
  apply le_trans _ size
  apply card_le_card_of_injOn (fun z => (value n z : ZMod p))
  · intro z hz
    obtain ⟨_,f,hf,he⟩ := mem_filter.mp hz
    refine mem_biUnion.mpr ⟨f,hf,?_⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (ok f hf)).mpr he)
  · exact h.inj.mono (show (↑(hits n F) : Set Bits) ⊆ ↑(words n) from
      fun _ hz => (mem_filter.mp hz).1)

theorem Pair.survives (h : Pair m n p q) (F : Finset (ZMod p)[X])
    (ok : ∀ f ∈ F, f ≠ 0)
    (room : 12 + (count n/q+1) + (∑ f ∈ F, f.natDegree) < count n) :
    ∃ z, Late m n z ∧ ∀ f ∈ F, f.eval (value n z : ZMod p) ≠ 0 := by
  have hs := h.sharp
  have hd := h.screens F ok
  have hc := complement m n
  have hn : ¬ slowWords m n ⊆ hits n F := by
    intro hv
    have := card_le_card hv
    omega
  obtain ⟨z,hz,hf⟩ := not_subset.mp hn
  obtain ⟨hw,hl⟩ := mem_filter.mp hz
  exact ⟨z,hl,fun f hmem he => hf (mem_filter.mpr ⟨hw,f,hmem,he⟩)⟩

/-- 指定轮筛及任何总次数不超过半个短字空间的等式族。
    保证的是存在通过这些检查的字，未把检测本身加入固定控制表。 -/
theorem robust (m b W : ℕ) (hm : 131072 ≤ m) (hw : 0 < W) :
    ∃ n p q, b < n.size ∧ n.Coprime W ∧ Pair m n p q ∧ ¬ n.Prime ∧
      (escaped m n).card ≤ 12 ∧
      ∀ F : Finset (ZMod p)[X], (∀ f ∈ F, f ≠ 0) →
        2*(∑ f ∈ F, f.natDegree) ≤ count n →
        ∃ z, Late m n z ∧ (∀ f ∈ F, f.eval (value n z : ZMod p) ≠ 0) ∧
          ∀ auth l, LiftReuse.test auth n (value n z) l =
            ⟨false,[(n-1)/6],[],none⟩ := by
  obtain ⟨n,p,q,hb,hw',_,h⟩ := family m b W 1 hm hw
  refine ⟨n,p,q,hb,hw',h,h.composite,h.exact.2,?_⟩
  intro F ok hd
  have hq := h.lo
  have hc := h.fit
  have div := Nat.mul_div_le (count n) q
  have := Nat.mul_le_mul_right (count n/q) (show 4 ≤ q by omega)
  obtain ⟨z,hl,hf⟩ := h.survives F ok (by omega)
  have := h.residue
  exact ⟨z,hl,hf,fun auth l => (hl.calls hm (by omega) auth l).2⟩

end
end BitRace.Replay.Composite.Semiprime

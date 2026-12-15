import Conjectures.PrimeCertificates.UniformPairResearch.Directions

namespace UniformPair.Reduced

open Finset

def peak (B l : ℕ) := l ^ Nat.log l B

def peaks (B : ℕ) := ((Icc 2 B).filter Nat.Prime).image (peak B)

theorem peak_spec {B l : ℕ} (hl : l.Prime) (h : l ≤ B) :
    0 < peak B l ∧ peak B l ≤ B ∧ ∀ j, l^j ≤ B → l^j ∣ peak B l := by
  have pos := hl.pos
  exact ⟨pow_pos pos _, Nat.pow_log_le_self _ (by omega),
    fun j hj => Nat.pow_dvd_pow _ (Nat.le_log_of_pow_le hl.one_lt hj)⟩

theorem peak_range {B r : ℕ} (hr : r ∈ peaks B) : 0 < r ∧ r ≤ B := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
  obtain ⟨le,pr⟩ := mem_filter.mp hl
  have h := peak_spec pr (mem_Icc.mp le).2
  exact ⟨h.1,h.2.1⟩

/-- 每个素数只保留一个幂即可保持整个区间的最小公倍数。 -/
theorem peaks_lcm (B : ℕ) : (peaks B).lcm id = Nat.lcmUpto B := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro r hr
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr (peak_range hr))
  · apply Finset.lcm_dvd
    intro r hr
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ r).mpr
    intro l j hl hd
    cases j with
    | zero => simp
    | succ j =>
      have hle : l^(j+1) ≤ B := (Nat.le_of_dvd lo hd).trans hi
      have h : l ≤ B := le_trans (Nat.le_self_pow (Nat.succ_ne_zero j) l) hle
      have mem : peak B l ∈ peaks B := mem_image.mpr
        ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le,h⟩, hl⟩,rfl⟩
      exact dvd_trans ((peak_spec hl h).2.2 _ hle) (Finset.dvd_lcm (f := id) mem)

def width (b : ℕ) := 2*b+1

def radius (b : ℕ) := spanBound (mass b (width b))

theorem radius_formula (b : ℕ) : radius b = 8*b*side b*(side b-1)^2+6 := by
  unfold radius spanBound mass width side
  rw [show 2*b+2-1 = 2*b+1 by omega]
  ring

theorem quartic (b : ℕ) : radius b = 64*b^4 + 128*b^3 + 80*b^2 + 16*b + 6 := by
  unfold radius spanBound mass width
  ring

def moduli (b : ℕ) := (peaks (radius b)).filter (fun r => side b * side b ≤ r)

/-- 只有排除整个新区间内的小因子后，才可对每个候选模数消去公共幂。 -/
theorem choose {n p q : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hq : q.Prime) (hdq : q ∣ n) (hne : q ≠ p) (big : radius n.size < n.minFac) :
    ∃ r ∈ moduli n.size, Separates (exponent n p (k := side n.size)) r := by
  let a := width n.size
  have hi := grid_inj hn hp hq hdq hne (a+1)
  by_contra! bad
  apply (large_lcm (mass n.size a)).not_ge
  refine (Nat.le_of_dvd (positive hi) ?_).trans (bound hn hp hd a)
  change Nat.lcmUpto (radius n.size) ∣ product n p a
  rw [← peaks_lcm]
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨pos,le⟩ := peak_range hr
  have cn : r.Coprime n := by
    apply Nat.coprime_of_dvd
    intro l hl h1 h2
    have hle := (Nat.le_of_dvd pos h1).trans le
    exact (big.trans_le (Nat.minFac_le_of_dvd hl.two_le h2)).not_ge hle
  apply divides cn (cn.of_dvd_right hd)
  intro sep
  exact bad r (mem_filter.mpr ⟨hr,grid_card pos sep⟩) sep

end UniformPair.Reduced

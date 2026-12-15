import BitRace.FixedFraction
import BitRace.Replay.LightProducts
import BitRace.Replay.FactorTen

/-! 按阶分组应用轻乘积，保留 p−1 的精确约数数量。三元积允许超过 p。 -/
namespace BitRace.ShortOrder.Triples

open Finset

def quotient (b : ℕ) := 3*(WordScan.width b+4)+1-b

def top (b j : ℕ) := (b+1)/2+j

theorem fit {p : ℕ} (hb : 2048 ≤ p.size) :
    (2^(WordScan.width p.size+4))^3 ≤ 2^quotient p.size * p := by
  have sl : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_left _ sl)
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold quotient WordScan.width;omega)

variable {p j k C : ℕ} {c : ZMod p} {A : Finset ℕ}

/-- 共同非零缩放可取蒙哥马利逆元，实际抽样长度保持不变。 -/
theorem light_classes (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(WordScan.width p.size+4))
    (lt : ∀ x ∈ A, x.divisors.card ≤ threshold p.size)
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^top p.size j) :
    A.card^3 ≤ (p-1).divisors.card^3 *
      (threshold p.size^5*(2^quotient p.size*2^top p.size j)) := by
  let : Fact p.Prime := ⟨hp⟩
  let ord (x : ℕ) := orderOf ((x : ZMod p)*c)
  let B := (p-1).divisors
  let part (r : ℕ) := A.filter (fun x => ord x = r)
  have mem (x) (hx : x ∈ A) : ord x ∈ B := by
    obtain ⟨lo,hi⟩ := small x hx
    have vol := Marked.square_fits hb
    have nz : (x : ZMod p) ≠ 0 := fun h => Nat.not_dvd_of_pos_of_lt lo
      (by nlinarith : x < p) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact Nat.mem_divisors.mpr
      ⟨orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (mul_ne_zero nz hc)),
        by have := hp.two_le;omega⟩
  have nz : p-1 ≠ 0 := by have := hp.two_le; omega
  have elem : 1 ∈ B := Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩
  obtain ⟨r,hr,eq⟩ := exists_mem_eq_sup B ⟨1,elem⟩ (fun i => (part i).card)
  have bound : A.card ≤ (part r).card * B.card := by
    apply card_le_mul_card_image_of_maps_to (f := ord) mem
    intro i hi
    rw [← eq]
    exact Finset.le_sup (f := fun i => (part i).card) hi
  have step : (part r).card^3 ≤ threshold p.size^5*(2^quotient p.size*2^top p.size j) := by
    by_cases ne : (part r).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨ax,val⟩ := mem_filter.mp hx
      have le : r ≤ 2^top p.size j := val ▸ bad _ ax
      have light : Light p r (2^(WordScan.width p.size+4)) (threshold p.size) c (part r) := by
        refine ⟨fun y h => small y (mem_filter.mp h).1,fun y h => lt y (mem_filter.mp h).1,?_⟩
        intro y hy
        rw [← (mem_filter.mp hy).2]
        exact pow_orderOf_eq_one _
      exact (light.cube hp (Nat.pos_of_mem_divisors hr) hc (fit hb)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))
    · rw [not_nonempty_iff_eq_empty.mp ne];simp
  refine (Nat.pow_le_pow_left bound 3).trans ?_
  rw [mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ step

end BitRace.ShortOrder.Triples

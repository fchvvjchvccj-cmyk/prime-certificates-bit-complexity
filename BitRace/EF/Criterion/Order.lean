import BitRace.EF.Criterion.Residue
import BitRace.EF.Criterion.Witness

/-!
先认证一个 F 阶元，再在少量位宽区间排除小除数。F 只需是 n−1 的因子。
本文件给出判据而非素因子表的提取算法，后者仍须计时。
-/

namespace BitRace.EF.Criterion

open Window

variable {p n F u y q k z a : ℕ}

/-- 所用的素因子必须覆盖 F 的全部不同素因子。实际取模时先把幂缩至 n 以内。 -/
def ExactOrder (n F y : ℕ) : Prop :=
  0 < y ∧ y < n ∧ y ^ F ≡ 1 [MOD n] ∧
    ∀ q ∈ F.primeFactors, n.Coprime (y ^ (F / q) - 1)

theorem exact_forces (hF : 0 < F) (he : ExactOrder n F y) : Forced n F := by
  intro d hd hv _
  have : Fact d.Prime := ⟨hd⟩
  have ht := power_one_iff.mpr (he.2.2.1.of_dvd hv)
  have hne : (y : ZMod d) ≠ 0 := by
    intro h
    rw [h, zero_pow hF.ne'] at ht
    exact zero_ne_one ht
  have ho : orderOf (y : ZMod d) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime ht
    intro q hq hqF h
    have hc := (he.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqF, hF.ne'⟩)).of_dvd_left hv
    apply hd.coprime_iff_not_dvd.mp hc
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ he.1)).mp (power_one_iff.mp h).symm
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

/-- 在素数上，从任一 F 阶单位获得可编码为整数的见证。 -/
theorem exact_of_unit (hp : p.Prime) (hF : 0 < F)
    {g : (ZMod p)ˣ} (hg : orderOf g = F) :
    ExactOrder p F (g : ZMod p).val := by
  have : Fact p.Prime := ⟨hp⟩
  have hy : 0 < (g : ZMod p).val := Nat.pos_of_ne_zero fun he =>
    g.ne_zero ((ZMod.val_eq_zero _).mp he)
  refine ⟨hy, ZMod.val_lt _, power_one_iff.mp ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one]
    rfl
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [hp.coprime_iff_not_dvd, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hy)]
    intro he
    have hx := power_one_iff.mpr he.symm
    rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val] at hx
    have hd := orderOf_dvd_of_pow_eq_one (show g ^ (F / q) = 1 from Units.ext hx)
    rw [hg] at hd
    have hpos := Nat.div_pos (Nat.le_of_dvd hF (Nat.mem_primeFactors.mp hq).2.1) hqp.pos
    exact Nat.not_dvd_of_pos_of_lt hpos (Nat.div_lt_self hF hqp.one_lt) hd

theorem exact_exists (hp : p.Prime) (hF : 0 < F) (h : p = F * u + 1) :
    ∃ y, ExactOrder p F y := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : 0 < u := Nat.pos_of_ne_zero (fun he => hp.ne_one (by rw [h, he]; simp))
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hg' : orderOf g = F * u := hg.trans (by omega)
  have hd : u ∣ orderOf g := hg'.symm ▸ dvd_mul_left _ _
  have ho : orderOf (g ^ u) = F := by
    rw [orderOf_pow_of_dvd hu.ne' hd, hg', Nat.mul_div_cancel _ hu]
  exact ⟨_, exact_of_unit hp hF ho⟩

/-- 在数值条件下，认证只需 F 的阶、相应素因子证明与余类排除包。 -/
theorem prime_iff_packet (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hn : n < (2 ^ z) ^ (4 * k)) (hf : (2 ^ z) ^ (k + 2) ≤ F)
    (hu : n = F * u + 1) (hn₀ : 2 ≤ n) :
    n.Prime ↔ ∃ y, ExactOrder n F y ∧ ∃ packet : Packet k z, Checked n F u packet := by
  have hF := lt_of_lt_of_le (by positivity : 0 < (2 ^ z : ℕ) ^ (k + 2)) hf
  constructor
  · intro hp
    obtain ⟨y, hy⟩ := exact_exists hp hF hu
    exact ⟨y, hy, residue_complete hk hz hn hF hp u⟩
  · rintro ⟨y, hy, packet, hc⟩
    exact residue_sound hk hz hn hf hu hn₀ (exact_forces hF hy) hc

/-- 一般覆盖可取 F = n−1，并不由此获得廉价分解。 -/
theorem prime_iff_some_packet (hk : 2 ≤ k) (hz : 4 * k < 2 ^ z)
    (hn : n < (2 ^ z) ^ (4 * k)) (hl : (2 ^ z) ^ (k + 2) < n) :
    n.Prime ↔ ∃ F u y, n = F * u + 1 ∧ (2 ^ z) ^ (k + 2) ≤ F ∧
      ExactOrder n F y ∧ ∃ packet : Packet k z, Checked n F u packet := by
  have hn₀ : 2 ≤ n := by
    have : 0 < (2 ^ z : ℕ) ^ (k + 2) := by positivity
    omega
  constructor
  · intro hp
    have hu : n = (n - 1) * 1 + 1 := by omega
    have hf : (2 ^ z) ^ (k + 2) ≤ n - 1 := by omega
    obtain ⟨y, h⟩ := (prime_iff_packet hk hz hn hf hu hn₀).mp hp
    exact ⟨n - 1, 1, y, hu, hf, h⟩
  · rintro ⟨F, u, y, hu, hf, he⟩
    exact (prime_iff_packet hk hz hn hf hu hn₀).mpr ⟨y, he⟩

/-- F 本身为素数时，投影失败当且仅当小底数落入 u 次单位根。 -/
theorem projection_iff (hp : p.Prime) (hq : q.Prime) (hu : p = q * u + 1)
    (ha : 0 < a) (hap : a < p) :
    ExactOrder p q (a ^ u % p) ↔ ¬ a ^ u ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have ha₀ : (a : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt ha hap ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hn : 0 < a ^ u % p := Nat.pos_of_ne_zero fun h =>
    Nat.not_dvd_of_pos_of_lt ha hap (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have hh : (a ^ u % p) ^ q ≡ 1 [MOD p] := by
    refine ((Nat.mod_modEq _ _).pow _).trans ?_
    rw [← pow_mul, mul_comm u q, show q * u = p - 1 by omega]
    exact power_one_iff.mp (ZMod.pow_card_sub_one_eq_one ha₀)
  have hc : p.Coprime (a ^ u % p - 1) ↔ ¬ a ^ u ≡ 1 [MOD p] := by
    rw [hp.coprime_iff_not_dvd, ← Nat.modEq_iff_dvd' hn]
    exact not_congr ⟨fun h => (Nat.mod_modEq _ _).symm.trans h.symm,
      fun h => ((Nat.mod_modEq _ _).trans h).symm⟩
  simp only [ExactOrder, hn, Nat.mod_lt _ hp.pos, hh, hq.primeFactors,
    Finset.mem_singleton, forall_eq, Nat.div_self hq.pos, pow_one, true_and]
  exact hc

end BitRace.EF.Criterion

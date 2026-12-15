import tools.e3.SingleLate
import tools.e3.CarrySweep
import LucasPair

/-! 对实际支付逐次平方费用的实现，区分原三轨与两轮合并单价。 -/
namespace BitRace.Replay.Composite.SingleLate

open BitRace.PlusTrace.EuclidStrip
open BitRace.ShortOrder BitRace.Marked.MontGuard BitRace.EF.Criterion LiveReuse

variable {t i c m d : ℕ}

theorem sizeBound (t : ℕ) : (input t).size ≤ 16*t+34 := by
  apply Nat.size_le.mpr
  have hp := Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (8*t)
  rw [← pow_mul,show 2*(8*t) = 16*t by ring] at hp
  have pos : 0 < 2^(16*t) := by positivity
  rw [pow_add]
  unfold input
  norm_num only [Nat.reducePow]
  omega

private theorem growth {k : ℕ} (h : 16 ≤ k) : 16*(46+13*(k+1))+34 ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem depthOK (h : Period t) :
    44+13*(input t).size.size+2 ≤ 2*t+1 ∧ 12 ∣ 2*t := by
  have hb := h.large
  have ht := h.big
  have hu := sizeBound t
  have hs : 16 < (input t).size.size := Nat.lt_size.mpr (by norm_num;omega)
  have hg := growth (by omega : 16 ≤ (input t).size.size-1)
  have := Nat.lt_size.mp (by omega : (input t).size.size-1 < (input t).size.size)
  exact ⟨by omega,(h.dvd 12 (by decide) (by decide)).trans (dvd_mul_left t 2)⟩

variable {j k E T c b : ℕ}

/-- 非空最高位起步的普通二进制幂，再扫描 j 位。 -/
theorem digits (lo : 3^k ≤ E) (hi : E < 2^(j+1)) : k ≤ j := by
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (((Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans lo).trans_lt hi)
  omega

theorem projection (h : Period t) (hl : d ≤ 2*t) :
    3^(4*t) ≤ 4358144962*3^(depth t d) ∧ 1804 ≤ 4*t := by
  have := h.big
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    (show 4*t ≤ depth t d by unfold depth;omega)).trans
    (Nat.le_mul_of_pos_left _ (by decide)),by omega⟩

theorem exceeds (h : Period t) (sz : b = (input t).size) (hc : c ≤ b)
    (lo : 3^(4*t) ≤ E) (hi : E < 2^(j+1))
    (bill : j*LucasPair.price 16384 (limbs b 16384) ≤ T)
    (fee : Dispatch.fixed 16384 b + T + 1 ≤ CM.V b + c + WordScan.width b) : False := by
  have ht := h.big
  have hb := h.large
  have hj := digits lo hi
  exact CarryTrap.Clock.too_many (by omega) hc (le_refl 902)
    ((LucasPair.charge (by omega : 1804 ≤ j) _ _).trans bill) fee

open BitRace.EF.Criterion.Sweep

variable {S : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} {J : Dispatch.Job e ext m S}

/-- 一个真实命中的字足够。这里不从抽象加法链推出每步的实际写回费用。 -/
theorem no_remaining {z : Bits} {l : List ℕ} (h : Period t)
    (bad : Bad m (input t) z) (hc : c ≤ (input t).size)
    (lo : 3^(4*t) ≤ E) (chain : Chain l) (atE : l[j]? = some E)
    (bill : j*LucasPair.price 16384 (limbs (input t).size 16384) ≤ J.steps (input t) z) :
    ¬ J.Remaining (input t) c := by
  have hi := (chain.exponent_le _ _ atE).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self j))
  exact fun fee => exceeds h rfl hc lo hi bill (fee z bad.live)

/-- 在一个给定低位类内，后继若对所有漏过的单位字都逐步付费，便不能满足全域时限。 -/
theorem obstruction (hm : 131072 ≤ m) (i : ℕ) (hi : i < 8) (c b : ℕ)
    (paid : ∀ t, Period t → b ≤ (input t).size → ∀ z, Bad m (input t) z →
      (Marked.base z).Coprime (input t) → (value (input t) z).Coprime (input t) →
      Marked.base z%64/8 = i → Miss (input t) (value (input t) z) →
      ∃ E l j, 3^(4*t) ≤ E ∧ Chain l ∧ l[j]? = some E ∧
        j*LucasPair.price 16384 (limbs (input t).size 16384) ≤ J.steps (input t) z) :
    ∃ n, b ≤ n.size ∧ ¬ n.Prime ∧ ¬ J.Remaining n c := by
  obtain ⟨t,h,sz,np,_,words⟩ := family hm (b+c)
  obtain ⟨z,bad,raw,unit,gate,failure⟩ := words i hi
  obtain ⟨E,l,j,low,chain,atE,bill⟩ := paid t h (by omega) z bad raw unit gate failure
  exact ⟨input t,by omega,np,no_remaining h bad (by omega) low chain atE bill⟩

end BitRace.Replay.Composite.SingleLate

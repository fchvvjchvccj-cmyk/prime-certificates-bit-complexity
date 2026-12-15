import BitRace.Replay.BoxWalk
import BitRace.BoxRace

/-! 应用于标记缩放系数。素数上可以完全判断失败，一般输入只能用来提前拒绝。 -/
namespace BitRace.AffineBox.Cut

variable {n x R H p : ℕ}

def reject (n x R H : ℕ) := probe ((x : ZMod n)*(R : ZMod n)⁻¹) H

theorem signed (cop : n.Coprime R) {j : ℕ} {y : ZMod n} :
    ((x : ZMod n)*(R : ZMod n)⁻¹)*j = y ↔ (x : ZMod n)*j = (R : ZMod n)*y := by
  have unit : (R : ZMod n)*(R : ZMod n)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one R cop.symm
  constructor
  · intro h
    rw [← h]
    calc
      _ = (R : ZMod n)*(R : ZMod n)⁻¹*(x*j) := by rw [unit,one_mul]
      _ = _ := by ring
  · intro h
    calc
      _ = ((x : ZMod n)*j)*(R : ZMod n)⁻¹ := by ring
      _ = (R : ZMod n)*(R : ZMod n)⁻¹*y := by rw [h];ring
      _ = _ := by rw [unit,one_mul]

theorem reject_iff (hn : H < n) (cop : n.Coprime R) :
    reject n x R H = true ↔ ¬ Separate n x R H := by
  rw [reject,probe_iff hn]
  unfold Short Separate
  push Not
  simp only [signed cop,mul_neg]
  constructor
  · rintro ⟨j,jp,le,i,hi,eq|eq⟩
    · exact ⟨j,jp,le,i,hi,fun ne => (ne eq).elim⟩
    · exact ⟨j,jp,le,i,hi,fun _ => eq⟩
  · rintro ⟨j,jp,le,i,hi,eq⟩
    exact ⟨j,jp,le,i,hi,or_iff_not_imp_left.mpr eq⟩

theorem early (hn : H < n) (stop : reject n x R H = true) : test n x R H = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have hp := checked pass
  obtain ⟨_,_,cop,unit⟩ := of_decide_eq_true pass
  exact (reject_iff hn cop).mp stop ((clean_iff hp.pos hp (dvd_refl _)).mp unit)

theorem on_prime (hp : p.Prime) (fit : p < H^4) (hn : H < p) (cop : p.Coprime R) :
    reject p x R H = true ↔ test p x R H = false := by
  refine ⟨early hn,fun fail => (reject_iff hn cop).mpr ?_⟩
  intro sep
  have pass : test p x R H = true := decide_eq_true
    ⟨hp.one_lt,fit,cop,(clean_iff hp.pos hp (dvd_refl p)).mpr sep⟩
  exact Bool.false_ne_true (fail.symm.trans pass)

theorem use_guard (hn : H < n) :
    (if reject n x R H then false else test n x R H) = test n x R H := by
  split
  next hit => exact (early hn hit).symm
  · rfl

theorem below (hb : 2048 ≤ n.size) : side n.size < n := by
  apply lt_of_lt_of_le _ (bound_size hb)
  apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
  unfold span
  omega

theorem prime_guard (hp : p.Prime) (hb : 2048 ≤ p.size) (K : ℕ) :
    reject p x (radix K p) (side p.size) = true ↔ sizeTest p x (radix K p) = false :=
  on_prime hp (fits p) (below hb) (unit_radix hp hb K)

end BitRace.AffineBox.Cut

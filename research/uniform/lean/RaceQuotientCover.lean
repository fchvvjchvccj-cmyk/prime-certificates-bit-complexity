import BitRace.ShortRace
import BitRace.EF.Criterion.ChainBudget

/-! 在已知余类内覆盖最小素因子的可能指数。无余类信息时取 F=1。
    证明中的约数集合只用于估算失败率，执行器不需要它。 -/

namespace BitRace.EF.Criterion.QuotientCover

open Finset LargeOrder Window

variable {n a p F T j e : ℕ}

def Covers (T : ℕ) (l : List ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ T → ∃ i ∈ l, k ∣ i

def band (T : ℕ) := (List.range (T+1)).filter (fun i => decide (T/2 < i))

theorem band_mem : j ∈ band T ↔ T/2 < j ∧ j ≤ T := by
  simp only [band, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

theorem cover (T : ℕ) : Covers T (band T) := by
  intro k hk ht
  refine ⟨T/k*k,band_mem.mpr ⟨?_,Nat.div_mul_le_self _ _⟩,dvd_mul_left _ _⟩
  have h := Nat.mod_lt T hk
  have hm := Nat.mod_add_div T k
  have he := Nat.mul_le_mul_right k (Nat.div_pos ht hk)
  rw [mul_comm k] at hm
  omega

/-- 累积量初值也含底数，排除底数在某个素因子上为零。 -/
def batch (n a F : ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | i :: l, c => batch n a F l (accumulate n c (Binary.compute n a (F*i)).1)

theorem batch_iff (hn : 1 < n) (ha : 0 < a) (l : List ℕ) (c : ℕ) :
    n.Coprime (batch n a F l c) ↔ n.Coprime c ∧ ∀ i ∈ l, n.Coprime (a^(F*i)-1) := by
  induction l generalizing c with
  | nil => simp [batch]
  | cons i l ih =>
    rw [batch,ih,Binary.value,combined hn ha]
    simp only [List.forall_mem_cons,and_assoc]

def limit (n F : ℕ) := (n.sqrt-1)/F

def test (n a F : ℕ) : Bool :=
  decide (1 < n ∧ 0 < a ∧ a < n ∧ 0 < F ∧
    n.Coprime (batch n a F (band (limit n F)) a))

theorem sound_cover {l : List ℕ} (hn : 1 < n) (ha : 0 < a)
    (forced : Forced n F) (hc : Covers (limit n F) l)
    (ok : n.Coprime (batch n a F l a)) : n.Prime := by
  obtain ⟨hu,hg⟩ := (batch_iff hn ha l a).mp ok
  by_contra h
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ n := Nat.minFac_dvd _
  have hs : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
  obtain ⟨k,hk⟩ := forced d hd hv hs
  have h₂ := hd.two_le
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hk; omega)
  have hk' : k ≤ limit n F := by
    have hf : 0 < F := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hk; omega)
    have hle : d ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using hs)
    rw [limit,Nat.le_div_iff_mul_le hf,mul_comm,← hk]
    omega
  obtain ⟨i,hi,hki⟩ := hc k hk₀ hk'
  have hdiv : d-1 ∣ F*i := by rw [hk]; exact Nat.mul_dvd_mul_left F hki
  have hh := (hg i hi).of_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one a hdiv)
  have : Fact d.Prime := ⟨hd⟩
  have hne : (a : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hd.coprime_iff_not_dvd.mp (hu.of_dvd_left hv)
  exact hd.coprime_iff_not_dvd.mp (hh.of_dvd_left hv)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp
      (power_one_iff.mp (ZMod.pow_card_sub_one_eq_one hne)).symm)

theorem sound (forced : Forced n F) (h : test n a F = true) : n.Prime := by
  rw [test,decide_eq_true_eq] at h
  exact sound_cover h.1 h.2.1 forced (cover _) h.2.2.2.2

theorem bare (h : test n a 1 = true) : n.Prime :=
  sound (fun _ _ _ _ => one_dvd _) h

theorem fromOrder (hf : 0 < F) {x : ℕ} (he : ExactOrder n F x)
    (h : test n a F = true) : n.Prime :=
  sound (exact_forces hf he) h

/-- 余类和底数可以相关。拒绝的素数字一定具有小阶。 -/
theorem failed (hp : p.Prime) (ha : 0 < a) (ha' : a < p) (hf : 0 < F)
    (bad : test p a F ≠ true) :
    ∃ d ∈ (p-1).divisors, d ≤ p.sqrt ∧ (a : ZMod p)^d = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha ha')
  let g := ZMod.unitOfCoprime a hu.symm
  have ho : orderOf g ∣ p-1 := by
    have h := orderOf_dvd_card (x := g)
    rwa [ZMod.card_units] at h
  have hg : (g : ZMod p) = a := ZMod.coe_unitOfCoprime _ _
  have ht := hp.two_le
  refine ⟨orderOf g,Nat.mem_divisors.mpr ⟨ho,by omega⟩,?_,?_⟩
  · by_contra! hl
    apply bad
    rw [test,decide_eq_true_eq]
    refine ⟨hp.one_lt,ha,ha',hf,(batch_iff hp.one_lt ha _ _).mpr ⟨hu,?_⟩⟩
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := band_mem.mp hi
    have hm := (Nat.le_div_iff_mul_le hf).mp hi₂
    rw [mul_comm] at hm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have he := power_one_iff.mpr ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mpr hd).symm
    rw [← hg,← Units.val_pow_eq_pow_val] at he
    have hh := orderOf_dvd_of_pow_eq_one (show g^(F*i) = 1 from Units.ext he)
    have := Nat.le_of_dvd (Nat.mul_pos hf (show 0 < i by omega)) hh
    omega
  · rw [← hg,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]

/-- 不限位数的存在性。原根只用于证明，不作为机器输入。 -/
theorem prime_iff (n : ℕ) : n.Prime ↔ ∃ a, test n a 1 = true := by
  refine ⟨?_,fun ⟨_,h⟩ => bare h⟩
  intro hp
  have : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let x := (g : ZMod n).val
  have hx : 0 < x := Nat.pos_of_ne_zero fun he => g.ne_zero ((ZMod.val_eq_zero _).mp he)
  have hlt : x < n := ZMod.val_lt _
  refine ⟨x,?_⟩
  by_contra hn
  have hu := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hlt)
  apply hn
  rw [test,decide_eq_true_eq]
  refine ⟨hp.one_lt,hx,hlt,by decide,(batch_iff hp.one_lt hx _ _).mpr ⟨hu,?_⟩⟩
  intro i hi
  have hi' := band_mem.mp hi
  rw [limit,Nat.div_one] at hi'
  rw [one_mul]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have he := power_one_iff.mpr ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr h).symm
  rw [show x = (g : ZMod n).val from rfl,ZMod.natCast_zmod_val,← Units.val_pow_eq_pow_val] at he
  have hh := orderOf_dvd_of_pow_eq_one (show g^i = 1 from Units.ext he)
  rw [hg] at hh
  have h₀ := Nat.le_of_dvd (show 0 < i by omega) hh
  have h₁ := hp.one_lt
  have h₂ : n.sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  omega

/-- 省掉底数的互素性会误收 9。未经验证的 F 也会误收 9。 -/
theorem guards :
    Nat.Coprime 9 (batch 9 3 1 (band (limit 9 1)) 1) ∧
    test 9 3 1 = false ∧ test 9 2 3 = true ∧ ¬ Nat.Prime 9 := by
  have hs : Nat.sqrt 9 = 3 := Nat.sqrt_eq' 3
  simp only [test,limit,hs,show band ((3-1)/1) = [2] by decide,
    show band ((3-1)/3) = [] by decide,batch,Binary.value]
  decide

end BitRace.EF.Criterion.QuotientCover

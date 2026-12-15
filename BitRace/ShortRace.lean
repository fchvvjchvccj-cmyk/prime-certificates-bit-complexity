import BitRace.OrderRace
import BitRace.EF.Criterion.PairRate

/-! 固定装载器接可变阶充分判据。扫描器保留高位标志，允许后端把它读作
    底数的高位，也允许读作长度标志再将低位加一。实际转换计入后端费用。 -/

namespace BitRace.WordScan

open Finset Replay EF.Criterion LargeOrder

/-- 固定长度下，不同完整随机串在目标素数上给出不同非零底数。 -/
structure Encoding (p : ℕ) (f : Bits → ℕ) : Prop where
  fits : ∀ z : Bits, z.length = WordScan.width p.size → 0 < f z ∧ f z < p
  inj : ∀ z w : Bits, z.length = WordScan.width p.size → w.length = WordScan.width p.size →
    f z = f w → z = w

def ordinary (z : Bits) := OrderSample.base z - 2^z.length + 1

theorem range_base (z : Bits) :
    2^z.length ≤ OrderSample.base z ∧ OrderSample.base z < 2^(z.length+1) := by
  have he : (OrderSample.base z).size = z.length+1 := by
    rw [← Nat.size_eq_bits_len,OrderSample.base_bits,List.length_append]
    rfl
  exact ⟨Nat.lt_size.mp (by omega),Nat.size_le.mp he.le⟩

theorem ordinary_bound (z : Bits) : 0 < ordinary z ∧ ordinary z ≤ 2^z.length := by
  obtain ⟨_,hs⟩ := range_base z
  rw [pow_succ] at hs
  unfold ordinary
  omega

theorem ordinary_inj (z w : Bits) (hl : z.length = w.length)
    (h : ordinary z = ordinary w) : z = w := by
  have h₁ := (range_base z).1
  have h₂ := (range_base w).1
  unfold ordinary at h
  rw [hl] at h₁ h
  apply OrderSample.base_inj
  omega

theorem ordinary_encoding {p : ℕ} (hb : 256 ≤ p.size) : Encoding p ordinary := by
  constructor
  · intro z hz
    have hs := width_small hb
    exact ⟨(ordinary_bound z).1,(ordinary_bound z).2.trans_lt
      ((Nat.pow_lt_pow_right (by decide) (by omega : z.length < z.length+1)).trans_le
      (Nat.lt_size.mp (by omega)))⟩
  · intro z w hz hw
    exact ordinary_inj z w (hz.trans hw.symm)

theorem marked_encoding {p : ℕ} (hb : 256 ≤ p.size) : Encoding p OrderSample.base :=
  ⟨fun _ hz => OrderSample.base_small (by omega) (hz.trans_le (width_small hb)),
    fun _ _ _ _ he => OrderSample.base_inj he⟩

namespace Backend

variable {S : Type} (B : Backend S) {p a c m : ℕ} {f : Bits → ℕ}

def Handles (p : ℕ) (f : Bits → ℕ) :=
  ∀ z : Bits, z.length = WordScan.width p.size →
    LargeOrder.test p (f z) = true → B.yes p z = true

theorem rejects (hp : p.Prime) (hf : Encoding p f) (h : B.Handles p f) :
    (B.tree p).bad.card ≤ ∑ d ∈ shortOrders p (p-1), d := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let I := (B.tree p).bad
  have len (i : ↥I) := (B.leaf p i.val).mp (mem_filter.mp i.property).1
  let g (i : ↥I) := ZMod.unitOfCoprime (f i.val)
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (hf.fits _ (len i)).1 (hf.fits _ (len i)).2)).symm
  have val (i : ↥I) : (g i : ZMod p).val = f i.val := by
    unfold g
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (hf.fits _ (len i)).2]
  have hi : Function.Injective g := by
    intro i j hi
    exact Subtype.ext (hf.inj _ _ (len i) (len j) ((val i).symm.trans
      ((congrArg (fun u : (ZMod p)ˣ => (u : ZMod p).val) hi).trans (val j))))
  have hh (i : ↥I) (_ : i ∈ (univ : Finset ↥I)) : orderOf (g i ^ 1)^3 ≤ p := by
    rw [pow_one]
    by_contra! ht
    have he := (pass_iff hp (g i)).mpr ht
    rw [val] at he
    exact (mem_filter.mp i.property).2 ((B.spec p _ (len i)).2.trans
      (h _ (len i) (test_iff.mpr he)))
  simpa only [card_univ,Fintype.card_coe,one_mul] using
    projected_count hp (mul_one (p-1)) univ g hi.injOn hh

theorem handles_cover (hp : p.Prime) (hb : 2^42 ≤ p.size)
    (hf : Encoding p f) (h : B.Handles p f) : B.Coverage p := by
  have ht : (p-1).divisors.card ≤ 2^Slim.overhead p.size := by
    apply DivisorBound.tau_bits (D := 32) (r := 5) _ _ (by decide)
    · have := hp.two_le; omega
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_size_self _)
  have hd := (B.rejects hp hf h).trans ((bound_shortOrders _ _).trans (Nat.mul_le_mul_right _ ht))
  right
  refine OrderSample.rare hd ?_
  intro z hz
  rw [(B.leaf p _).mp (mem_filter.mp hz).1, OrderSample.width,Nat.size_le]
  have hi : Slim.overhead p.size + radius p.size + p.size.size + 1 < WordScan.width p.size := by
    have hh := (Slim.fits hb).1
    unfold Slim.threshold Slim.width at hh
    unfold WordScan.width
    omega
  have hs := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  apply lt_of_le_of_lt _ hs
  rw [pow_add,pow_add,pow_add,pow_one]
  have hbase := Nat.mul_le_mul_right (2^Slim.overhead p.size * 2^radius p.size)
    (Nat.lt_size_self p.size).le
  linarith only [hbase]

/-- 通用后端的交接。允许同一台机器对不同整数选择不同的单射。
    小输入由后端处理，其余输入不再需要另给素数覆盖性或成功概率假设。 -/
theorem word_frozen [Fintype S] (f : ℕ → Bits → ℕ)
    (hm : 1024 + 2*a ≤ m) (hl : 2^42 ≤ m)
    (fit : ∀ p : ℕ, p.Prime → m ≤ p.size → Encoding p (f p))
    (small : ∀ n : ℕ, n.size < m →
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime) ∧
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true))
    (spec : ∀ n : ℕ, m ≤ n.size → ∀ z : Bits, z.length = WordScan.width n.size →
      B.yes n z = LargeOrder.test n (f n z))
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen hm ?_ (fun p hp hs => (small p hs).2 hp) e2 e3 ?_
  · intro n z hz h
    rcases lt_or_ge n.size m with hs | hs
    · exact (small n hs).1 z hz h
    · rw [spec n hs z hz] at h
      exact sound (test_iff.mp h)
  · intro p hp hs
    apply B.handles_cover hp (hl.trans hs) (fit p hp hs)
    intro z hz ht
    exact (spec p hs z hz).trans ht

/-- 短正整数的编码可以整体乘以同一个域单位。
    因而允许把装入的整数直接当成蒙哥马利表示，省去逐字的初始模转换。 -/
theorem scaled_rate [NeZero p] (hp : p.Prime) (hb : 2048 ≤ p.size) (c : (ZMod p)ˣ)
    (hf : Encoding p f)
    (hs : ∀ z : Bits, z.length = WordScan.width p.size → f z < 2^(z.length+1))
    (h : B.Handles p (fun z => ((f z : ZMod p)*c.val).val)) :
    (B.tree p).bad.card * (8*p.size) ≤ 2^WordScan.width p.size := by
  let I := (B.tree p).bad
  have len (z : Bits) (hz : z ∈ I) := (B.leaf p z).mp (mem_filter.mp hz).1
  have hi : Set.InjOn f (↑I) := fun z hz w hw he => hf.inj z w (len z hz) (len w hw) he
  rw [← card_image_of_injOn hi]
  apply Tuples.pair_rate hp hb rfl c
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hf.fits z (len z hz)).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hs z (len z hz)).trans_eq (by rw [len z hz]; rfl)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨h₀,h₁⟩ := hf.fits _ (len z hz)
    let g := ZMod.unitOfCoprime (f z)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₀ h₁)).symm * c
    have hv : (g : ZMod p) = (f z : ZMod p)*c.val := by
      unfold g
      rw [Units.val_mul,ZMod.coe_unitOfCoprime]
    have hno : ¬ Pass p ((g^1 : (ZMod p)ˣ) : ZMod p).val := by
      rw [pow_one,hv]
      intro hh
      exact (mem_filter.mp hz).2 ((B.spec p _ (len z hz)).2.trans
        (h _ (len z hz) (test_iff.mpr hh)))
    simpa only [one_mul,hv] using Tuples.root_of_failed hp (mul_one (p-1)) g hno

theorem narrow_frozen [Fintype S] (f : Bits → ℕ)
    (hm : 1024 + 2*a ≤ m) (hl : 2048 ≤ m)
    (fit : ∀ p : ℕ, p.Prime → m ≤ p.size → Encoding p f)
    (short : ∀ z, f z < 2^(z.length+1))
    (small : ∀ n : ℕ, n.size < m →
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime) ∧
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true))
    (spec : ∀ n : ℕ, m ≤ n.size → ∀ z : Bits, z.length = WordScan.width n.size →
      B.yes n z = LargeOrder.test n (f z))
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen hm ?_ (fun p hp hs => (small p hs).2 hp) e2 e3 ?_
  · intro n z hz h
    rcases lt_or_ge n.size m with hs | hs
    · exact (small n hs).1 z hz h
    rw [spec n hs z hz] at h
    exact sound (test_iff.mp h)
  · intro p hp hs
    have : Fact p.Prime := ⟨hp⟩
    have hf := fit p hp hs
    have hr := B.scaled_rate hp (hl.trans hs) 1 hf (fun z _ => short z) (by
      intro z hz ht
      simp only [Units.val_one, mul_one, ZMod.val_natCast_of_lt (hf.fits _ hz).2] at ht
      exact (spec p hs z hz).trans ht)
    right
    apply OrderSample.rare (le_refl _)
    intro z hz
    rw [(B.leaf p _).mp (mem_filter.mp hz).1, OrderSample.width, Nat.size_le]
    have hp' : 0 < (B.tree p).bad.card := card_pos.mpr ⟨z,hz⟩
    nlinarith only [hr,Nat.mul_pos (show 0 < p.size by omega) hp']

end Backend
end BitRace.WordScan

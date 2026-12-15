import tools.e3.Semiprime

/-! 对实际短字计数。每个长度为 q 的区间最多有 13 个例外。 -/
namespace BitRace.Replay.Composite.Semiprime

open Finset Polynomial LiveReuse
open Classical
noncomputable section

variable {m n p q : ℕ}

def index (n : ℕ) (z : Bits) := OrderSample.base z - count n

theorem interval {z : Bits} (hz : z.length = WordScan.width n.size) :
    count n ≤ OrderSample.base z ∧ OrderSample.base z < 2*count n := by
  have h : (OrderSample.base z).size = WordScan.width n.size+1 := by
    rw [← Nat.size_eq_bits_len,OrderSample.base_bits,List.length_append,hz]
    rfl
  have lo := Nat.lt_size.mp (show WordScan.width n.size < (OrderSample.base z).size by omega)
  have hi := Nat.size_le.mp h.le
  rw [pow_succ'] at hi
  exact ⟨lo,hi⟩

private theorem exists_word (n j : ℕ) (hj : j < count n) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧ OrderSample.base z = count n + j :=
  encode (Nat.le_add_right _ _) (by rw [pow_succ']; change _ < 2*count n; omega)

def word (n j : ℕ) := if h : j < count n then (exists_word n j h).choose else []

theorem spec {j : ℕ} (h : j < count n) :
    (word n j).length = WordScan.width n.size ∧ OrderSample.base (word n j) = count n+j := by
  rw [word,dite_eq_left h]
  exact (exists_word n j h).choose_spec

def words (n : ℕ) := (range (count n)).image (word n)

theorem words_card (n : ℕ) : (words n).card = count n := by
  rw [words,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have h := congrArg OrderSample.base eq
  rw [(spec (mem_range.mp hi)).2,(spec (mem_range.mp hj)).2] at h
  omega

theorem mem_words {z : Bits} : z ∈ words n ↔ z.length = WordScan.width n.size := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (spec (mem_range.mp hj)).1
  · intro h
    obtain ⟨hl,hu⟩ := interval h
    have ht : index n z < count n := by unfold index; omega
    refine mem_image.mpr ⟨_,mem_range.mpr ht,OrderSample.base_inj ?_⟩
    rw [(spec ht).2,index,Nat.add_sub_of_le hl]

theorem Pair.unique (h : Pair m n p q) {z y : Bits}
    (hz : z.length = WordScan.width n.size) (hy : y.length = WordScan.width n.size)
    (hr : (value n z : ZMod q) = (value n y : ZMod q))
    (he : index n z/q = index n y/q) : z = y := by
  have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  have hx := (h.raw z).trans ((ha.mul_right (radix n)).trans (h.raw y).symm)
  have ho : Odd q := h.odd.of_dvd_nat (by rw [h.eq]; exact dvd_mul_left _ _)
  have hc : q.Coprime 8 := (Nat.coprime_two_right.mpr ho).pow_right 3
  have hb := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    (Nat.ModEq.add_right_cancel' 3 hx)
  have ha' := Nat.ModEq.sub_right (interval hz).1 (interval hy).1 hb
  change index n z % q = index n y % q at ha'
  have hd := Nat.div_add_mod (index n z) q
  rw [he,ha',Nat.div_add_mod] at hd
  apply OrderSample.base_inj
  have := (interval hz).1
  have := (interval hy).1
  unfold index at hd
  omega

theorem rare (h : Pair m n p q) {D : Finset Bits}
    (len : ∀ z ∈ D, z.length = WordScan.width n.size)
    (miss : ∀ z ∈ D, ¬ Late m n z) :
    D.card ≤ 13*(count n/q+1) := by
  have : Fact q.Prime := ⟨h.small⟩
  let f : (ZMod q)[X] := X^13-X
  have deg : f.natDegree = 13 := natDegree_X_pow_sub_X (by decide)
  have ne : f ≠ 0 := fun he => by rw [he,natDegree_zero] at deg; contradiction
  have size : f.roots.toFinset.card ≤ 13 :=
    f.roots.toFinset_card_le.trans ((card_roots' f).trans deg.le)
  let pool := f.roots.toFinset ×ˢ range (count n/q+1)
  have cap : pool.card ≤ 13*(count n/q+1) := by
    unfold pool
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ size
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun z => ((value n z : ZMod q),index n z/q))
  · intro z hz
    refine mem_product.mpr ⟨?_,mem_range.mpr ?_⟩
    · have eq : (value n z : ZMod q)^13 = (value n z : ZMod q) :=
        Classical.byContradiction fun hn => miss z hz (h.late (len z hz) hn)
      rw [Multiset.mem_toFinset,mem_roots ne,IsRoot.def]
      simp [f,eq]
    · obtain ⟨hl,hu⟩ := interval (len z hz)
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by unfold index; omega))
  · intro z hz y hy eq
    exact h.unique (len z hz) (len y hy) (congrArg Prod.fst eq) (congrArg Prod.snd eq)

def skipped (m n : ℕ) := (words n).filter (fun z => ¬ Late m n z)
def slowWords (m n : ℕ) := (words n).filter (Late m n)

theorem complement (m n : ℕ) : (slowWords m n).card + (skipped m n).card = count n := by
  rw [slowWords,skipped,card_filter_add_card_filter_not,words_card]

theorem density (h : Pair m n p q) : q * (skipped m n).card ≤ 26*count n := by
  have hlen : ∀ z ∈ skipped m n, z.length = WordScan.width n.size :=
    fun _ hz => mem_words.mp (mem_filter.mp hz).1
  have hd := rare h hlen (fun _ hz => (mem_filter.mp hz).2)
  have hm := Nat.mul_le_mul_left q hd
  have ht := Nat.mul_div_le (count n) q
  have hq := h.fit
  nlinarith only [hm,ht,hq]

theorem many {r : ℕ} (hr : 0 < r) (h : Pair m n p q) (hq : 26*r < q) :
    r*(skipped m n).card < count n ∧ (slowWords m n).Nonempty := by
  have pos : 0 < count n := by unfold count; positivity
  have small : r*(skipped m n).card < count n := by
    by_cases he : (skipped m n).card = 0
    · simpa [he]
    have ht := Nat.mul_lt_mul_of_pos_right hq (Nat.pos_of_ne_zero he)
    have hh := ht.trans_le (density h)
    rw [mul_assoc] at hh
    exact Nat.lt_of_mul_lt_mul_left hh
  refine ⟨small,card_pos.mp ?_⟩
  have := Nat.le_mul_of_pos_left (skipped m n).card hr
  have := complement m n
  omega

/-- r、轮筛和位长起点均可预先指定。字按固定扫描器的原始输入计数。 -/
theorem abundant (m b wheel r : ℕ) (hm : 131072 ≤ m) (hw : 0 < wheel) (hr : 0 < r) :
    ∃ n p q, b < n.size ∧ n.Coprime wheel ∧ Pair m n p q ∧ ¬ n.Prime ∧
      r * (skipped m n).card < (words n).card ∧ (slowWords m n).Nonempty ∧
      ∀ z ∈ slowWords m n, Late m n z ∧
        ∀ auth l,
          ShortOrder.Prefix.Reuse.test auth n (value n z) (2::l) =
            ⟨false,[(n-1)/2],[],none⟩ ∧
          LiftReuse.test auth n (value n z) l = ⟨false,[(n-1)/6],[],none⟩ := by
  obtain ⟨n,p,q,hb,hc,hq,h⟩ := family m b wheel (26*r) hm hw
  obtain ⟨hd,hs⟩ := many hr h hq
  refine ⟨n,p,q,hb,hc,h,h.composite,by rw [words_card]; exact hd,hs,?_⟩
  intro z hz
  have hv := (mem_filter.mp hz).2
  have := h.residue
  exact ⟨hv,hv.calls hm (by omega)⟩

end
end BitRace.Replay.Composite.Semiprime

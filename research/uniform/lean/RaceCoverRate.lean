import RaceQuotientCover

/-! 任意正的逐字参数 F 都享有同一失败率界。沿用短字装载器，
    只要求正确实现时限内的后端，不把数学批处理当作免费指令。 -/

namespace BitRace.EF.Criterion.QuotientCover

open Finset LargeOrder Tuples WordScan Replay

variable {p b w : ℕ} {A : Finset ℕ}

def tax (b : ℕ) := 4 * 2^16 + (b+15)/16

theorem room (hb : 2^24 ≤ b) (hw : w = Slim.width b) :
    (w+1)*2 < b ∧
    tax b*2 + tax ((w+1)*2) + (b+1)/2 + (b.size+3)*2 ≤ w*2 := by
  have hs : b.size ≤ b/256 := Nat.size_le.mpr
    (lt_of_lt_of_le (by omega) (Slim.size_control (j := b/256) (by omega)))
  unfold tax
  unfold Slim.width at hw
  omega

theorem rate [NeZero p] (hp : p.Prime) (hb : 2^24 ≤ p.size) (hw : w = Slim.width p.size)
    (pos : ∀ x ∈ A, 0 < x) (bound : ∀ x ∈ A, x < 2^(w+1))
    (bad : ∀ x ∈ A, ∃ F, 0 < F ∧ test p x F ≠ true) :
    A.card * (8*p.size) ≤ 2^w := by
  classical
  obtain ⟨h₁,h₂⟩ := room hb hw
  have hfit : (2^(w+1))^(1+1) ≤ p := by rw [← pow_mul]; exact Nat.lt_size.mp h₁
  have hlt : 2^(w+1) ≤ p := Nat.lt_size.mp (by omega)
  have hn := hp.two_le
  let V := (p-1).divisors.filter (fun d => d ≤ p.sqrt)
  let L (d : ℕ) := A.filter (fun x : ℕ => (x : ZMod p)^d = 1)
  have hv : V.Nonempty := ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
    Nat.le_sqrt.mpr (by omega)⟩⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image V (fun e => (L e).card) hv
  have ha : A ⊆ V.biUnion L := by
    intro x hx
    obtain ⟨F,hF,h⟩ := bad x hx
    obtain ⟨i,hi,hs,hr⟩ := failed hp (pos x hx) ((bound x hx).trans_le hlt) hF h
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hs⟩,mem_filter.mpr ⟨hx,hr⟩⟩
  have ht : (p-1).divisors.card ≤ 2^tax p.size :=
    DivisorBound.tau_bits (D := 16) (r := 4) (by omega)
      ((Nat.sub_le _ _).trans_lt (Nat.lt_size_self _)) (by decide)
  have hc : A.card ≤ 2^tax p.size * (L d).card := by
    calc
      _ ≤ ∑ j ∈ V, (L j).card := (card_le_card ha).trans card_biUnion_le
      _ ≤ ∑ _ ∈ V, (L d).card := sum_le_sum hmax
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans ht)
  have hd' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    (show 0 < p-1 by omega)
  have h₃ (x : ℕ) (hx : x ∈ L d) := pos x (mem_filter.mp hx).1
  have h₄ (x : ℕ) (hx : x ∈ L d) := bound x (mem_filter.mp hx).1
  have hr := distinct_values hp hd' 1 h₃ h₄
    (fun _ hx => by simpa only [Units.val_one,mul_one] using (mem_filter.mp hx).2) hfit
  have hs : p.sqrt < 2^((p.size+1)/2) := by
    rw [Nat.sqrt_lt,← sq,← pow_mul]
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : (L d).card^2 ≤ 2^tax ((w+1)*2) * 2^((p.size+1)/2) := by
    have hm := pack_bound (r := 1) (C := 2^tax ((w+1)*2)) h₃ h₄ (fun j hj he =>
      DivisorBound.tau_bits (D := 16) (r := 4) hj (by rwa [pow_mul]) (by decide))
    rw [pow_one] at hm
    exact hm.trans (Nat.mul_le_mul_left _ (hr.trans ((mem_filter.mp hd).2.trans hs.le)))
  have hj : 8*p.size ≤ 2^(p.size.size+3) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_right 8 (Nat.lt_size_self _).le
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul hc hj) 2).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- 后端可在通过新判据时提前走其他可靠分支。参数不必独立于随机字。 -/
theorem coverage {S : Type} (B : Backend S) (hp : p.Prime) (hb : 2^24 ≤ p.size)
    (f : Bits → ℕ) (hf : Encoding p f) (hs : ∀ z, f z < 2^(z.length+1))
    (handles : ∀ z : Bits, z.length = WordScan.width p.size →
      ∃ F, 0 < F ∧ (test p (f z) F = true → B.yes p z = true)) : B.Coverage p := by
  have : Fact p.Prime := ⟨hp⟩
  let I := (B.tree p).bad
  have len (z : Bits) (hz : z ∈ I) := (B.leaf p z).mp (mem_filter.mp hz).1
  have hi : Set.InjOn f (↑I) := fun z hz w hw he => hf.inj z w (len z hz) (len w hw) he
  have hr : I.card * (8*p.size) ≤ 2^WordScan.width p.size := by
    rw [← card_image_of_injOn hi]
    apply rate hp hb rfl
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (hf.fits z (len z hz)).1
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (hs z).trans_eq (by rw [len z hz]; rfl)
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨F,hF,hh⟩ := handles z (len z hz)
      exact ⟨F,hF,fun h => (mem_filter.mp hz).2 ((B.spec p _ (len z hz)).2.trans (hh h))⟩
  right
  apply OrderSample.rare (le_refl _)
  intro z hz
  rw [len z hz, OrderSample.width, Nat.size_le]
  have hp' : 0 < I.card := card_pos.mpr ⟨z,hz⟩
  change 2*p.size*I.card < _
  nlinarith only [hr,Nat.mul_pos (show 0 < p.size by omega) hp']

/-- 同一台固定程序的条件归约。大输入可完全取 F=1。 -/
theorem frozen {S : Type} (B : Backend S) [Fintype S] {a c m : ℕ}
    (hm : 1024 + 2*a ≤ m) (hl : 2^24 ≤ m)
    (small : ∀ n : ℕ, n.size < m →
      (∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = true → n.Prime) ∧
      (n.Prime → ∃ z : Bits, z.length = WordScan.width n.size ∧ B.yes n z = true))
    (spec : ∀ n : ℕ, m ≤ n.size → ∀ z : Bits, z.length = WordScan.width n.size →
      B.yes n z = test n (ordinary z) 1)
    (e2 : ∀ q : ℕ, q.Prime → m ≤ q.size → B.Deadline q a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine B.frozen hm ?_ (fun q hq hs => (small q hs).2 hq) e2 e3 ?_
  · intro n z hz h
    rcases lt_or_ge n.size m with hs | hs
    · exact (small n hs).1 z hz h
    rw [spec n hs z hz] at h
    exact bare h
  · intro q hq hs
    refine coverage B hq (hl.trans hs) ordinary (ordinary_encoding (by omega)) ?_ ?_
    · intro z
      exact (ordinary_bound z).2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    · intro z hz
      exact ⟨1,by decide,fun h => (spec q hs z hz).trans h⟩

/-- 小输入用有限穷举，仍不需要因子。这里只固定外延行为。 -/
def choose (m n : ℕ) (z : Bits) : Bool :=
  if n.size < m then (List.range n).any (fun i => test n i 1)
  else test n (ordinary z) 1

theorem tiny {m n : ℕ} (hn : n.size < m) (z : Bits) :
    choose m n z = true ↔ n.Prime := by
  rw [choose,ite_eq_left hn,List.any_eq_true]
  constructor
  · rintro ⟨_,_,h⟩
    exact bare h
  · intro hp
    obtain ⟨i,hi⟩ := (prime_iff n).mp hp
    refine ⟨i,List.mem_range.mpr ?_,hi⟩
    rw [test,decide_eq_true_eq] at hi
    exact hi.2.2.1

theorem reduce {S : Type} (B : Backend S) [Fintype S] {a c m : ℕ}
    (hm : 1024 + 2*a ≤ m) (hl : 2^24 ≤ m)
    (spec : ∀ n : ℕ, ∀ z : Bits, z.length = WordScan.width n.size →
      B.yes n z = choose m n z)
    (e2 : ∀ q : ℕ, q.Prime → m ≤ q.size → B.Deadline q a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → B.Deadline n c) : D3.Frozen := by
  refine frozen B hm hl ?_ ?_ e2 e3
  · intro n hn
    constructor
    · intro z hz h
      exact (tiny hn z).mp ((spec n z hz).symm.trans h)
    · intro hp
      refine ⟨List.replicate (WordScan.width n.size) false,List.length_replicate,?_⟩
      exact (spec _ _ List.length_replicate).trans ((tiny hn _).mpr hp)
  · intro n hn z hz
    rw [spec n z hz,choose,ite_eq_right (not_lt.mpr hn)]

end BitRace.EF.Criterion.QuotientCover

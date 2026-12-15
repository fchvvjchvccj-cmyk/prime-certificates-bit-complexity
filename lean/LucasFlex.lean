import LucasFusion

/-! 在同一条加法链上用两个已有幂的差检查奇因子。模数无需预先通过素性检查。 -/
namespace LucasFlex

variable {R : Type*} [CommRing R]

private theorem unitSub {x : R} {j : ℕ} (h : IsUnit (x ^ j - 1)) :
    IsUnit (x - 1) := by
  apply isUnit_of_dvd_unit _ h
  simpa using sub_dvd_pow_sub_pow x (1 : R) j

theorem unitPow {x : R} {j q : ℕ} (hq : 1 < q) (hx : x ^ q = 1)
    (hj : j.Coprime q) : IsUnit (x ^ j - 1) ↔ IsUnit (x - 1) := by
  refine ⟨unitSub, fun h => ?_⟩
  obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hj hq
  have hv' : (x ^ j) ^ v = x := by
    rw [← pow_mul, ← Nat.mod_add_div (j * v) q, hv, pow_add, pow_mul, hx,
      one_pow, mul_one, pow_one]
  apply unitSub (j := v)
  rwa [hv']

-- 将两个幂同时平移 b，比较只需一次加减和一次互素检查。
theorem shifted {h q j b : ℕ} {a : R} (ha : a ^ h = -1) (hh : 0 < h)
    (hq : 1 < q) (ho : Odd q) (hd : q ∣ h) (hj : j.Coprime q) :
    IsUnit (a ^ (2 * h / q) - 1) ↔
      IsUnit (a ^ (b + j * (h / q)) - (-1) ^ j * a ^ b) := by
  have ua : IsUnit a := by
    apply isUnit_of_dvd_unit (dvd_pow_self a hh.ne')
    rw [ha]
    exact isUnit_one.neg
  let x := -(a ^ (h / q))
  have hx : x ^ q = 1 := by
    unfold x
    rw [ho.neg_pow, ← pow_mul, Nat.div_mul_cancel hd, ha, neg_neg]
  have left : a ^ (2 * h / q) = x ^ 2 := by
    unfold x
    rw [Nat.mul_div_assoc _ hd, mul_comm 2, pow_mul, neg_sq]
  have right : a ^ (b + j * (h / q)) - (-1) ^ j * a ^ b =
      a ^ b * (-1) ^ j * (x ^ j - 1) := by
    have s : ((-1 : R) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm j, pow_mul, neg_sq, one_pow, one_pow]
    unfold x
    rw [pow_add, mul_comm j, pow_mul, neg_eq_neg_one_mul (a ^ _), mul_pow]
    linear_combination -a ^ b * (a ^ (h / q)) ^ j * s
  rw [left, right, IsUnit.mul_iff, and_iff_right ((ua.pow b).mul (isUnit_one.neg.pow j)),
    unitPow hq hx hj, unitPow hq hx (Nat.coprime_two_left.mpr ho)]

-- 每个因子可独立选择一对下标。完整性和因子素性留给证书外层。
theorem conditions {N h : ℕ} (hn : Odd N) (hh : 0 < h) (a : ZMod N)
    (Q : Finset ℕ) (b j : ℕ → ℕ)
    (valid : ∀ q ∈ Q, 1 < q ∧ Odd q ∧ q ∣ h ∧ (j q).Coprime q) :
    ((a ^ (2 * h) = 1 ∧ IsUnit (a ^ (2 * h / 2) - 1)) ∧
      ∀ q ∈ Q, IsUnit (a ^ (2 * h / q) - 1)) ↔
    (a ^ h = -1 ∧ ∀ q ∈ Q,
      IsUnit (a ^ (b q + j q * (h / q)) - (-1) ^ j q * a ^ b q)) := by
  rw [LucasFusion.lucasTwo hn (dvd_mul_right 2 h) a, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  apply and_congr_right
  intro ha
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  obtain ⟨lt, ho, hd, hj⟩ := valid q hq
  exact shifted ha hh lt ho hd hj


open LucasFusion

-- 两种固定代表元都能构造，任选费用较小的一种。Q 仅含奇因子。
def halfCost (h : ℕ) (Q : Finset ℕ) (q : ℕ) :=
  binary (h / weight Q) + binary q + (Nat.clog 2 Q.card + 1) * (weight Q).log2 - q.log2

def fullCost (h : ℕ) (F : Finset ℕ) :=
  binary (2 * h / weight F) + (Nat.clog 2 F.card + 1) * (weight F).log2 - 1

theorem twoBounds {h : ℕ} {Q : Finset ℕ} (hh : 0 < h) (hne : Q.Nonempty)
    (hp : ∀ q ∈ Q, 1 < q ∧ Odd q) (hd : weight Q ∣ h) (a N : ℕ) :
    ∃ W n j, Run (fun x y => x*y % N) {a % N} W n ∧ a^h % N ∈ W ∧
      (∀ q ∈ Q, j.Coprime q ∧ a^(j*(h/q)) % N ∈ W) ∧
      n ≤ min (halfCost h Q (Q.min' hne)) (fullCost h (insert 2 Q)) := by
  have dvd (q : ℕ) (hq : q ∈ Q) : q ∣ h :=
    (Finset.dvd_prod_of_mem (fun x => x) hq).trans hd
  rcases le_total (halfCost h Q (Q.min' hne)) (fullCost h (insert 2 Q)) with le | le
  · obtain ⟨W, n, r, wh, wq, cost⟩ :=
      lucasHeap hh hne (fun q hq => (hp q hq).1) hd a N
    rw [min_eq_left le]
    refine ⟨W, n, 1, r, wh, fun q hq => ⟨Nat.coprime_one_left _, ?_⟩, ?_⟩
    · simpa using wq q hq
    · unfold halfCost
      omega
  · let F := insert 2 Q
    have ht : 2 ∈ F := Finset.mem_insert_self _ _
    have hf : F.Nonempty := ⟨2, ht⟩
    have pf : ∀ q ∈ F, 1 < q := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | mem
      · decide
      · exact (hp q mem).1
    have dn : 2 ∉ Q := fun h2 => (by decide : ¬Odd (2 : ℕ)) (hp 2 h2).2
    have df : weight F ∣ 2 * h := by
      unfold F weight
      rw [Finset.prod_insert dn]
      exact Nat.mul_dvd_mul_left 2 hd
    obtain ⟨w, n, r, hw, cost⟩ := heapQuotients (by omega : 0 < 2 * h) hf pf df
    have run := replay r a N
    rw [Finset.image_singleton, pow_one] at run
    have get (q : ℕ) (hq : q ∈ F) :=
      Finset.mem_image_of_mem (fun e => a ^ e % N) (hw q hq)
    rw [min_eq_right le]
    refine ⟨_, n, 2, run, ?_, fun q hq => ⟨Nat.coprime_two_left.mpr (hp q hq).2, ?_⟩, ?_⟩
    · simpa using get 2 ht
    · rw [← Nat.mul_div_assoc _ (dvd q hq)]
      exact get q (Finset.mem_insert_of_mem hq)
    · have lm : F.min' hf = 2 := le_antisymm (Finset.min'_le F 2 ht) (pf _ (F.min'_mem hf))
      rw [lm, show Nat.log2 2 = 1 from rfl] at cost
      change n ≤ fullCost h F
      unfold fullCost
      omega


-- 以 4r 为界。小指数指令控制首次越界的时刻，大指数指令按不同值计费。
private def reach (B p x : ℕ) : Prop :=
  0 < x ∧ (x ≤ B → x ≤ 2 ^ p) ∧ (B < x → B < 2 * 2 ^ p)

private def large (B : ℕ) (v : Finset ℕ) := v.filter (B < ·)

private theorem count {B p n : ℕ} {v w : Finset ℕ} (r : Chain v w n)
    (start : ∀ x ∈ v, reach B p x) :
    ∃ t, t + (large B w).card ≤ p + (large B v).card + n ∧
      ∀ x ∈ w, reach B t x := by
  induction r generalizing p with
  | nil => exact ⟨p, by omega, start⟩
  | @step v x y hx hy =>
    have a := start _ hx
    have b := start _ hy
    unfold reach at a b
    by_cases hi : B < x + y
    · refine ⟨p, ?_, ?_⟩
      · unfold large
        rw [Finset.filter_insert, ite_eq_left hi]
        have := Finset.card_insert_le (x + y) (v.filter (B < ·))
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | mem
        · unfold reach
          omega
        · exact start _ mem
    · refine ⟨p + 1, ?_, ?_⟩
      · unfold large
        rw [Finset.filter_insert, ite_eq_right hi]
        omega
      · intro z hz
        unfold reach
        rw [pow_succ]
        rcases Finset.mem_insert.mp hz with rfl | mem
        · omega
        · have := start _ mem
          unfold reach at this
          omega
  | seq _ _ l r =>
    obtain ⟨s, hs, vs⟩ := l start
    obtain ⟨t, ht, vt⟩ := r vs
    exact ⟨t, by omega, vt⟩

private theorem parents {v w n} (r : Chain v w n) {z : ℕ} (hz : z ∈ w) :
    z ∈ v ∨ ∃ x ∈ w, ∃ y ∈ w, x + y = z := by
  induction r with
  | nil => exact .inl hz
  | step hx hy =>
    rcases Finset.mem_insert.mp hz with rfl | mem
    · exact .inr ⟨_, Finset.mem_insert_of_mem hx, _, Finset.mem_insert_of_mem hy, rfl⟩
    · exact .inl mem
  | seq _ r l ih =>
    rcases ih hz with h | h
    · rcases l h with hv | ⟨x, hx, y, hy, e⟩
      · exact .inl hv
      · exact .inr ⟨x, r.sub hx, y, r.sub hy, e⟩
    · exact .inr h

-- 传统目标 6r、10r、15r 都超过 4r，且无法只用这三项和小项合成 15r。
theorem fixedLower (k : ℕ) {w n} (chain : Chain {1} w n)
    (a : 6 * 2^k ∈ w) (b : 10 * 2^k ∈ w) (c : 15 * 2^k ∈ w) :
    k + 6 ≤ n := by
  let r := 2^k
  have hr : 0 < r := Nat.two_pow_pos _
  change 6 * r ∈ w at a
  change 10 * r ∈ w at b
  change 15 * r ∈ w at c
  obtain ⟨p, cost, hw⟩ := count (B := 4*r) (p := 0) chain (by
    simp only [Finset.mem_singleton, reach, pow_zero]
    intro x hx
    omega)
  have he : large (4*r) {1} = ∅ := by
    unfold large
    rw [Finset.filter_singleton, ite_eq_right (by omega)]
  rw [he, Finset.card_empty] at cost
  have hp : k + 2 ≤ p := by
    have h := (hw _ a).2.2 (by omega)
    by_contra! bad
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ k + 1 by omega)
    rw [pow_succ] at u
    unfold r at *
    omega
  obtain ⟨x, hx, y, hy, eq⟩ := (parents chain c).resolve_left (by simp)
  have extra : ∃ z ∈ w, 4*r < z ∧ z ≠ 6*r ∧ z ≠ 10*r ∧ z ≠ 15*r := by
    have px := (hw _ hx).1
    have py := (hw _ hy).1
    by_contra! no
    have := no x hx
    have := no y hy
    omega
  obtain ⟨z, hz, lz, e1, e2, e3⟩ := extra
  have sub : ({z, 6*r, 10*r, 15*r} : Finset ℕ) ⊆ large (4*r) w := by
    simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton, large, Finset.mem_filter]
    rintro i (rfl | rfl | rfl | rfl) <;> exact ⟨by assumption, by omega⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at card
  omega

-- 要达到超过最大值四分之三的指数，前面只能全部是倍增。
private def growth (v : Finset ℕ) (p : ℕ) :=
  (∀ x ∈ v, x = 2^p ∨ 2*x ≤ 2^p) ∨ (∀ x ∈ v, 4*x ≤ 3*2^p)

private theorem grow {v w n p} (chain : Chain v w n) (hv : growth v p) :
    growth w (p+n) := by
  induction chain generalizing p with
  | nil => exact hv
  | @step v x y hx hy =>
    unfold growth at *
    rw [pow_succ]
    rcases hv with h | h
    · have a := h _ hx
      have b := h _ hy
      by_cases e : x + y = 2^p * 2
      · left
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | mem
        · exact .inl e
        · have := h _ mem
          omega
      · right
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | mem
        · omega
        · have := h _ mem
          omega
    · right
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | mem
      · have a := h _ hx
        have b := h _ hy
        omega
      · have := h _ mem
        omega
  | seq _ _ l r => rw [← Nat.add_assoc]; exact r (l hv)

theorem flexLower (k : ℕ) {w n} (chain : Chain {1} w n) (c : 15 * 2^k ∈ w) :
    k + 5 ≤ n := by
  have g := grow (p := 0) chain (by left; simp)
  rw [zero_add] at g
  by_contra! bad
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ k + 4 by omega)
  rw [pow_add] at u
  have pos := Nat.two_pow_pos k
  rcases g with h | h
  · have v := h _ c
    by_cases e : n = k + 4
    · rw [e, pow_add] at v
      norm_num at v
      omega
    · have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ k + 3 by omega)
      rw [pow_add] at t
      norm_num at t
      omega
  · have := h _ c
    norm_num at u
    omega

-- 从 r 开始，依次生成 2r、3r、5r、10r、15r。传统方案另补 6r。
theorem familyUpper (k : ℕ) :
    ∃ w, Chain {1} w (k+5) ∧ 3*2^k ∈ w ∧ 5*2^k ∈ w ∧ 10*2^k ∈ w ∧
      15*2^k ∈ w ∧ Chain {1} (insert (6*2^k) w) (k+6) := by
  let r := 2^k
  obtain ⟨v, run, hv⟩ := ladder (v := {1}) (a := 1) (by simp) k
  have h : r ∈ v := by simpa [term, r] using hv k le_rfl
  have c2 := run.seq (.step h h)
  rw [show r+r = 2*r by omega] at c2
  have c3 := c2.seq (.step (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem h))
  rw [show 2*r+r = 3*r by omega] at c3
  have c5 := c3.seq (.step (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rw [show 3*r+2*r = 5*r by omega] at c5
  have c10 := c5.seq (.step (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
  rw [show 5*r+5*r = 10*r by omega] at c10
  have c15 := c10.seq (.step (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rw [show 10*r+5*r = 15*r by omega] at c15
  refine ⟨_, c15, by simp [r], by simp [r], by simp [r], by simp [r], ?_⟩
  rw [show 6*2^k = 3*r + 3*r by unfold r; omega]
  exact c15.seq (.step (by simp) (by simp))

-- 实现采用的另一条最短链先连续平方 k+2 次，再算 5r、10r、15r。
-- 两个互素检查分别使用 5r-0 和 4r-r 这两个指数差。
theorem shiftedUpper (k : ℕ) :
    ∃ w, Chain {1} w (k+5) ∧ 2^k ∈ w ∧ 4*2^k ∈ w ∧ 5*2^k ∈ w ∧ 15*2^k ∈ w := by
  let r := 2^k
  obtain ⟨v, run, hv⟩ := ladder (v := {1}) (a := 1) (by simp) (k+2)
  have h : r ∈ v := by simpa [term, r] using hv k (by omega)
  have h4 : 4*r ∈ v := by
    simpa [term, r, pow_add, mul_comm] using hv (k+2) le_rfl
  have c5 := run.seq (.step h4 h)
  rw [show 4*r+r = 5*r by omega] at c5
  have c10 := c5.seq (.step (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
  rw [show 5*r+5*r = 10*r by omega] at c10
  have c15 := c10.seq (.step (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rw [show 10*r+5*r = 15*r by omega] at c15
  exact ⟨_, c15, by simp [← show r = 2^k from rfl, h],
    by simp [← show r = 2^k from rfl, h4], by simp [r], by simp [r]⟩

end LucasFlex

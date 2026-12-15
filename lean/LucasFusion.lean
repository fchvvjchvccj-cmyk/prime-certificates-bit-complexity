import Mathlib

/-!
Lucas 证书的共享模幂。用可复用的值集合描述直线程序，
每条乘法指令（包括平方）计一步，串接程序不收费。
-/

namespace LucasFusion
open Finset

inductive Run {α : Type} [DecidableEq α] (op : α → α → α) :
    Finset α → Finset α → ℕ → Prop where
  | nil (v) : Run op v v 0
  | step {v x y} : x ∈ v → y ∈ v → Run op v (insert (op x y) v) 1
  | seq {u v w n k} : Run op u v n → Run op v w k → Run op u w (n + k)

theorem Run.sub {α : Type} [DecidableEq α] {op : α → α → α}
    {v w n} (r : Run op v w n) : v ⊆ w := by
  induction r with
  | nil => exact Subset.rfl
  | step => exact subset_insert _ _
  | seq _ _ i j => exact Subset.trans i j

abbrev Chain := Run (· + · : ℕ → ℕ → ℕ)

-- 不要求模数为素数，也不使用逆元。
theorem replay {v w n} (r : Chain v w n) (a N : ℕ) :
    Run (fun x y => x * y % N) (v.image fun e => a ^ e % N)
      (w.image fun e => a ^ e % N) n := by
  induction r with
  | nil => exact .nil _
  | @step v x y hx hy =>
    rw [image_insert, pow_add, Nat.mul_mod (a ^ x) (a ^ y)]
    exact .step (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  | seq _ _ i j => exact .seq i j

def bits (n : ℕ) := n.bitIndices.toFinset
def term (a i : ℕ) := a * 2 ^ i

theorem bits_sum (a n : ℕ) : (bits n).sum (term a) = a * n := by
  unfold bits term
  rw [← Finset.mul_sum, List.sum_toFinset _ Nat.bitIndices_nodup,
    Nat.sum_map_two_pow_bitIndices]

theorem bits_pos {n : ℕ} (hn : 0 < n) : 0 < (bits n).card := by
  by_contra! h
  have e := bits_sum 1 n
  rw [card_eq_zero.mp (by omega : (bits n).card = 0), sum_empty, one_mul] at e
  omega

theorem bits_range {n h : ℕ} (hn : 0 < n) (lh : n.log2 ≤ h) :
    bits n ⊆ range (h + 1) := by
  intro i hi
  rw [bits, List.mem_toFinset, Nat.mem_bitIndices] at hi
  apply mem_range.mpr
  by_contra! he
  rw [Nat.testBit_eq_false_of_lt ((Nat.log2_lt hn.ne').mp (by omega : n.log2 < i))] at hi
  contradiction

theorem ladder {a : ℕ} {v : Finset ℕ} (ha : a ∈ v) (h : ℕ) :
    ∃ w, Chain v w h ∧ ∀ i ≤ h, term a i ∈ w := by
  induction h with
  | zero => exact ⟨_, .nil v, by simp [term, ha]⟩
  | succ h ih =>
    obtain ⟨u, ru, hu⟩ := ih
    refine ⟨_, .seq ru (.step (hu h le_rfl) (hu h le_rfl)), ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact mem_insert.mpr (.inl (by simp [term, pow_succ, mul_two, mul_add]))
    · exact mem_insert.mpr (.inr (hu i (by omega)))

-- 已有一个累积值，每个额外位置恰好再用一次乘法。
theorem extend {v : Finset ℕ} {a c : ℕ} (hc : c ∈ v)
    (s : Finset ℕ) (hs : ∀ i ∈ s, term a i ∈ v) :
    ∃ w, Chain v w s.card ∧ s.sum (term a) + c ∈ w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .nil v, by simpa using hc⟩
  | @insert i s hi ih =>
    obtain ⟨u, ru, hu⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, sum_insert hi, add_assoc]
    exact ⟨_, .seq ru (.step (ru.sub (hs i (mem_insert_self _ _))) hu), mem_insert_self _ _⟩

theorem gather {v : Finset ℕ} {a : ℕ} {s : Finset ℕ}
    (hp : 0 < s.card) (hs : ∀ i ∈ s, term a i ∈ v) :
    ∃ w, Chain v w (s.card - 1) ∧ s.sum (term a) ∈ w := by
  obtain ⟨i, hi⟩ := card_pos.mp hp
  obtain ⟨w, rw', hw⟩ := extend (hs i hi) (s.erase i)
    (fun j hj => hs j (mem_of_mem_erase hj))
  rw [card_erase_of_mem hi] at rw'
  rw [sum_erase_add _ _ hi] at hw
  exact ⟨w, rw', hw⟩

def binary (x : ℕ) := x.log2 + ((bits x).card - 1)
def saving (x y : ℕ) :=
  min x.log2 y.log2 + ((bits x ∩ bits y).card - 1)

-- 从同一个 a 出发，恰好节省较短的平方链和重复形成公共乘积的成本。
theorem fusedPair {v : Finset ℕ} {a x y : ℕ} (ha : a ∈ v)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ w n, Chain v w n ∧ a*x ∈ w ∧ a*y ∈ w ∧
      n + saving x y = binary x + binary y ∧ n ≤ 2 * max x.log2 y.log2 := by
  let h := max x.log2 y.log2
  let C := bits x ∩ bits y
  have cx : C ⊆ bits x := inter_subset_left
  have cy : C ⊆ bits y := inter_subset_right
  have bx := bits_range hx (le_max_left x.log2 y.log2)
  have by' := bits_range hy (le_max_right x.log2 y.log2)
  have hu : (bits x ∪ bits y).card ≤ h+1 :=
    (card_le_card (union_subset bx by')).trans (card_range _).le
  have eq : (bits x ∪ bits y).card + C.card = (bits x).card + (bits y).card :=
    card_union_add_card_inter _ _
  have px := bits_pos hx
  have py := bits_pos hy
  obtain ⟨u, ru, iu⟩ := ladder ha h
  have ix : ∀ i ∈ bits x, term a i ∈ u := fun i hi =>
    iu i (Nat.le_of_lt_succ (mem_range.mp (bx hi)))
  have iy : ∀ i ∈ bits y, term a i ∈ u := fun i hi =>
    iu i (Nat.le_of_lt_succ (mem_range.mp (by' hi)))
  unfold saving binary
  by_cases hc : 0 < C.card
  · obtain ⟨t, rt, ht⟩ := gather hc (fun i hi => ix i (cx hi))
    obtain ⟨p, rp, hp⟩ := extend ht (bits x \ C)
      (fun i hi => rt.sub (ix i (mem_sdiff.mp hi).1))
    obtain ⟨q, rq, hq⟩ := extend (rp.sub ht) (bits y \ C)
      (fun i hi => rp.sub (rt.sub (iy i (mem_sdiff.mp hi).1)))
    rw [sum_sdiff cx, bits_sum] at hp
    rw [sum_sdiff cy, bits_sum] at hq
    have lx := card_sdiff_add_card_eq_card cx
    have ly := card_sdiff_add_card_eq_card cy
    exact ⟨_, _, .seq (.seq (.seq ru rt) rp) rq, rq.sub hp, hq,
      by unfold C h at *; omega, by unfold C h at *; omega⟩
  · obtain ⟨p, rp, hp⟩ := gather px ix
    obtain ⟨q, rq, hq⟩ := gather py (fun i hi => rp.sub (iy i hi))
    rw [bits_sum] at hp hq
    exact ⟨_, _, .seq (.seq ru rp) rq, rq.sub hp, hq,
      by unfold C h at *; omega, by unfold C h at *; omega⟩

def weight (Q : Finset ℕ) := Q.prod (fun q => q)

private theorem weightLog {Q : Finset ℕ} (hq : 0 < Q.card) (hp : ∀ q ∈ Q, 1 < q) :
    0 < weight Q ∧ 1 ≤ (weight Q).log2 := by
  obtain ⟨q, h⟩ := card_pos.mp hq
  have hp' : 0 < weight Q := prod_pos (fun i hi => Nat.zero_lt_of_lt (hp i hi))
  have hd : q ∣ weight Q := dvd_prod_of_mem (fun i => i) h
  exact ⟨hp', (Nat.le_log2 hp'.ne').mpr (by
    rw [pow_one]
    exact le_trans (hp q h) (Nat.le_of_dvd hp' hd))⟩

private theorem oneLeaf {v : Finset ℕ} {m a : ℕ} {Q : Finset ℕ}
    (hk : Q.card ≤ 1) (hp : ∀ q ∈ Q, 1 < q) (ha : a ∈ v)
    (hm : a * weight Q = m) : ∀ q ∈ Q, m / q ∈ v := by
  intro q hq
  have eq : Q = {q} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun hr => card_le_one.mp hk r hr q hq, fun h => h.symm ▸ hq⟩
  have hmq : a * q = m := by simpa [weight, eq] using hm
  rw [← hmq, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt (hp q hq))]
  exact ha

-- 两个子树都有至少一个因子，每个分叉从逐层的粗界中再扣除两步。
theorem share (m d : ℕ) (Q : Finset ℕ) (lo : 0 < Q.card) (hi : Q.card ≤ 2^d)
    (hp : ∀ q ∈ Q, 1 < q) (v : Finset ℕ) (a : ℕ) (ha : a ∈ v)
    (hm : a * weight Q = m) :
    ∃ w n, Chain v w n ∧ (∀ q ∈ Q, m / q ∈ w) ∧
      n + 2 * (Q.card - 1) ≤ 2 * (weight Q).log2 * d := by
  induction d generalizing Q v a with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨_, _, .nil v, oneLeaf hi hp ha hm, by omega⟩
  | succ d ih =>
    by_cases small : Q.card ≤ 1
    · exact ⟨_, _, .nil v, oneLeaf small hp ha hm, by omega⟩
    rw [pow_succ] at hi
    obtain ⟨A, sa, ca⟩ := exists_subset_card_eq (show Q.card / 2 ≤ Q.card by omega)
    let B := Q \ A
    have cb : B.card = Q.card - A.card := card_sdiff_of_subset sa
    have pa : ∀ q ∈ A, 1 < q := fun q h => hp q (sa h)
    have pb : ∀ q ∈ B, 1 < q := fun q h => hp q (mem_sdiff.mp h).1
    obtain ⟨xa, la⟩ := weightLog (by omega : 0 < A.card) pa
    obtain ⟨xb, lb⟩ := weightLog (by omega : 0 < B.card) pb
    have prod : weight B * weight A = weight Q := prod_sdiff (f := fun i => i) sa
    have logs : (weight B).log2 + (weight A).log2 ≤ (weight Q).log2 := by
      rw [← prod, Nat.le_log2 (Nat.mul_pos xb xa).ne', pow_add]
      exact Nat.mul_le_mul (Nat.log2_self_le xb.ne') (Nat.log2_self_le xa.ne')
    obtain ⟨u, k, ru, ha', hb', _, lk⟩ := fusedPair ha xb xa
    obtain ⟨t, i, rt, ta, li⟩ := ih A (by omega) (by omega) pa u _ ha'
      (by rw [mul_assoc, prod, hm])
    obtain ⟨w, j, rw', wb, lj⟩ := ih B (by omega) (by omega) pb t _ (rt.sub hb')
      (by rw [mul_assoc, mul_comm (weight A), prod, hm])
    refine ⟨_, _, .seq (.seq ru rt) rw', ?_, ?_⟩
    · intro q hq
      by_cases h : q ∈ A
      · exact rw'.sub (ta q h)
      · exact wb q (mem_sdiff.mpr ⟨hq, h⟩)
    · have bound := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 logs)
      rw [mul_add, add_mul] at bound
      rw [mul_add, mul_one]
      omega

-- 用同一指数两次调用融合引理，公共部分就是整个乘积。
private theorem scale {v : Finset ℕ} {a t : ℕ} (ha : a ∈ v) (ht : 0 < t) :
    ∃ w n, Chain v w n ∧ a*t ∈ w ∧ n = binary t := by
  obtain ⟨w, n, r, h, _, e, _⟩ := fusedPair ha ht ht
  rw [saving, min_self, inter_self] at e
  exact ⟨w, n, r, h, by unfold binary at *; omega⟩

-- 先建余因子的幂，复用最小因子处的商补出 m，最后按相同成本在模环重放。
theorem lucas {m : ℕ} {Q : Finset ℕ} (hm : 0 < m) (hne : Q.Nonempty)
    (hp : ∀ q ∈ Q, 1 < q) (hd : weight Q ∣ m) (a N : ℕ) :
    ∃ W n, Run (fun x y => x*y % N) {a % N} W n ∧
      a^m % N ∈ W ∧ (∀ q ∈ Q, a^(m/q) % N ∈ W) ∧
      n + 2 * (Q.card - 1) ≤ binary (m / weight Q) + binary (Q.min' hne) +
        2 * (weight Q).log2 * Nat.clog 2 Q.card := by
  have pq := (weightLog (card_pos.mpr hne) hp).1
  have hr : 0 < m / weight Q := Nat.div_pos (Nat.le_of_dvd hm hd) pq
  obtain ⟨v, i, ri, hri, li⟩ := scale (mem_singleton_self (1 : ℕ)) hr
  rw [one_mul] at hri
  obtain ⟨w, j, rj, hw, lj⟩ := share m _ Q (card_pos.mpr hne)
    (Nat.le_pow_clog (by decide : 1 < 2) _) hp v _ hri (Nat.div_mul_cancel hd)
  let q := Q.min' hne
  have hq : q ∈ Q := Q.min'_mem hne
  have dvd : q ∣ weight Q := dvd_prod_of_mem (fun x => x) hq
  obtain ⟨t, k, rk, hmk, lk⟩ := scale (hw q hq) (Nat.zero_lt_of_lt (hp q hq))
  rw [Nat.div_mul_cancel (dvd.trans hd)] at hmk
  have r := replay ((ri.seq rj).seq rk) a N
  rw [image_singleton, pow_one] at r
  exact ⟨_, _, r, mem_image_of_mem _ hmk, fun x hx => mem_image_of_mem _ (rk.sub (hw x hx)),
    by unfold q at *; omega⟩

end LucasFusion

namespace LucasFusion
open Multiset

private theorem monoLog {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : x.log2 ≤ y.log2 :=
  (Nat.le_log2 (hx.trans_le h).ne').mpr ((Nat.log2_self_le hx.ne').trans h)

-- 从本轮尚可计费的子多重集中取走一项，其值至少等于当前最小项。
private theorem charge {x : ℕ} {R T : Multiset ℕ} (ht : T ≤ x ::ₘ R)
    (hp : 0 < T.card) (hl : ∀ z ∈ R, x ≤ z) :
    ∃ U ≤ R, U.card + 1 = T.card ∧ x * U.prod ≤ T.prod := by
  by_cases h : x ∈ T
  · obtain ⟨U, rfl⟩ := exists_cons_of_mem h
    exact ⟨U, (cons_le_cons_iff x).mp ht, (card_cons _ _).symm, (prod_cons _ _).ge⟩
  · have sub : T ≤ R := by
      apply le_iff_count.mpr
      intro z
      by_cases e : z = x
      · subst z
        rw [count_eq_zero.mpr h]
        exact Nat.zero_le _
      · simpa [count_cons, e] using le_iff_count.mp ht z
    obtain ⟨z, hz⟩ := exists_mem_of_ne_zero (card_pos.mp hp)
    have hx := hl z (mem_of_le sub hz)
    obtain ⟨U, rfl⟩ := exists_cons_of_mem hz
    exact ⟨U, (le_cons_self U z).trans sub, (card_cons _ _).symm,
      by rw [prod_cons]; exact Nat.mul_le_mul_right _ hx⟩

-- 每次合并最小的两项，逆序用融合分叉求商幂。
-- d 是剩余的整轮数，T 是当前轮尚未计费的项，l 是下一次出堆的下界。
private theorem heapShare (m : ℕ) (v : Finset ℕ) (S T : Multiset ℕ) (l d : ℕ)
    (hs : 0 < S.card) (hl : 0 < l) (low : ∀ z ∈ S, l ≤ z)
    (ht : T ≤ S) (cap : 2 * S.card ≤ 2 * 2^d + T.card)
    (hd : S.prod ∣ m) (ha : m / S.prod ∈ v) :
    ∃ w n, Chain v w n ∧ (∀ q ∈ S, m / q ∈ w) ∧
      n + l.log2 ≤ (d + 1) * S.prod.log2 + T.prod.log2 := by
  by_cases done : S.card ≤ 2^d
  · cases d with
    | zero =>
      rw [pow_zero] at done
      obtain ⟨x, hx⟩ := exists_mem_of_ne_zero (card_pos.mp hs)
      have lx := monoLog hl (low x hx)
      obtain ⟨R, rfl⟩ := exists_cons_of_mem hx
      rw [card_cons] at done
      have er : R = 0 := card_eq_zero.mp (by omega)
      subst R
      simp only [prod_cons, prod_zero, mul_one] at ha ⊢
      refine ⟨_, _, .nil v, ?_, by omega⟩
      simpa using ha
    | succ d =>
      rw [pow_succ] at done
      obtain ⟨w, n, r, h, c⟩ := heapShare m v S S l d hs hl low le_rfl (by omega) hd ha
      refine ⟨w, n, r, h, ?_⟩
      rw [add_mul, one_mul]
      omega
  have two : 2 ≤ S.card := by have := Nat.two_pow_pos d; omega
  obtain ⟨x, hx, hxMin⟩ := exists_min_image (fun i => i) (card_pos.mp hs)
  have xl := low x hx
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hx
  rw [card_cons] at two
  obtain ⟨y, hy, hyMin⟩ := exists_min_image (fun i => i) (card_pos.mp (by omega : 0 < R.card))
  have xy : x ≤ y := hxMin y (mem_cons_of_mem hy)
  have xp := hl.trans_le xl
  have yp := xp.trans_le xy
  obtain ⟨B, rfl⟩ := exists_cons_of_mem hy
  obtain ⟨U, subU, sizeU, payX⟩ := charge ht (by omega)
    (fun z hz => hxMin z (mem_cons_of_mem hz))
  obtain ⟨V, subV, sizeV, payY⟩ := charge subU (by omega)
    (fun z hz => hyMin z (mem_cons_of_mem hz))
  have low' : ∀ z ∈ (x*y) ::ₘ B, y ≤ z := by
    intro z hz
    rcases mem_cons.mp hz with rfl | h
    · exact Nat.le_mul_of_pos_left _ xp
    · exact hyMin z (mem_cons_of_mem h)
  have eq : ((x*y) ::ₘ B).prod = (x ::ₘ y ::ₘ B).prod := by
    rw [prod_cons, prod_cons, prod_cons, mul_assoc]
  have small : ((x*y) ::ₘ B).card + 1 = (x ::ₘ y ::ₘ B).card := by simp
  have sub := subV.trans (le_cons_self B (x*y))
  obtain ⟨u, i, ri, hu, ci⟩ := heapShare m v ((x*y) ::ₘ B) V y d
    (by simp) yp low' sub (by omega) (by rwa [eq]) (by rwa [eq])
  rw [eq] at ci
  have dvd : x * y ∣ m := (Multiset.dvd_prod (mem_cons_self (x*y) B)).trans (by rwa [eq])
  obtain ⟨w, j, rj, wy, wx, _, cj⟩ :=
    fusedPair (hu _ (mem_cons_self _ _)) xp yp
  refine ⟨_, _, .seq ri rj, ?_, ?_⟩
  · intro q hq
    rcases mem_cons.mp hq with rfl | hq
    · rwa [← Nat.div_mul_cancel dvd, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ xp]
    rcases mem_cons.mp hq with rfl | hq
    · rwa [← Nat.div_mul_cancel dvd, ← mul_assoc, Nat.mul_div_cancel _ yp]
    exact rj.sub (hu _ (mem_cons_of_mem hq))
  · have pv : 0 < V.prod :=
      prod_pos (fun z hz => yp.trans_le (low' z (mem_of_le sub hz)))
    have pt : 0 < T.prod :=
      prod_pos (fun z hz => hl.trans_le (low z (mem_of_le ht hz)))
    have pay : x.log2 + y.log2 + V.prod.log2 ≤ T.prod.log2 := by
      rw [Nat.le_log2 pt.ne', pow_add, pow_add, mul_assoc]
      exact (Nat.mul_le_mul (Nat.log2_self_le xp.ne')
        ((Nat.mul_le_mul (Nat.log2_self_le yp.ne') (Nat.log2_self_le pv.ne')).trans payY)).trans payX
    have ll := monoLog hl xl
    have lx := monoLog xp xy
    omega
termination_by (d, S.card)
decreasing_by
  · apply Prod.Lex.left
    omega
  · apply Prod.Lex.right
    subst_vars
    simp

theorem heapQuotients {m : ℕ} {Q : Finset ℕ} (hm : 0 < m) (hne : Q.Nonempty)
    (hp : ∀ q ∈ Q, 1 < q) (hd : weight Q ∣ m) :
    ∃ w n, Chain {1} w n ∧ (∀ q ∈ Q, m/q ∈ w) ∧
      n + (Q.min' hne).log2 ≤ binary (m / weight Q) +
        (Nat.clog 2 Q.card + 1) * (weight Q).log2 := by
  let q := Q.min' hne
  have hq : q ∈ Q := Q.min'_mem hne
  have pq := (weightLog (Finset.card_pos.mpr hne) hp).1
  have hr : 0 < m / weight Q := Nat.div_pos (Nat.le_of_dvd hm hd) pq
  obtain ⟨v, i, ri, hri, li⟩ := scale (Finset.mem_singleton_self (1 : ℕ)) hr
  rw [one_mul] at hri
  have eq : Q.val.prod = weight Q := by rw [Finset.prod_val]; rfl
  have size : Q.val.card = Q.card := rfl
  have cap := Nat.le_pow_clog (by decide : 1 < 2) Q.card
  obtain ⟨w, j, rj, hw, lj⟩ := heapShare m v Q.val 0 q (Nat.clog 2 Q.card)
    (Finset.card_pos.mpr hne) (Nat.zero_lt_of_lt (hp q hq))
    (fun z hz => Finset.min'_le Q z hz) (zero_le _) (by omega)
    (by rwa [eq]) (by rwa [eq])
  rw [eq, prod_zero, show Nat.log2 1 = 0 from rfl] at lj
  exact ⟨_, _, ri.seq rj, hw, by unfold q at *; omega⟩

theorem lucasHeap {m : ℕ} {Q : Finset ℕ} (hm : 0 < m) (hne : Q.Nonempty)
    (hp : ∀ q ∈ Q, 1 < q) (hd : weight Q ∣ m) (a N : ℕ) :
    ∃ W n, Run (fun x y => x*y % N) {a % N} W n ∧
      a^m % N ∈ W ∧ (∀ q ∈ Q, a^(m/q) % N ∈ W) ∧
      n + (Q.min' hne).log2 ≤ binary (m / weight Q) + binary (Q.min' hne) +
        (Nat.clog 2 Q.card + 1) * (weight Q).log2 := by
  let q := Q.min' hne
  have hq : q ∈ Q := Q.min'_mem hne
  obtain ⟨w, j, rj, hw, lj⟩ := heapQuotients hm hne hp hd
  have dvd : q ∣ weight Q := Finset.dvd_prod_of_mem (fun x => x) hq
  obtain ⟨t, k, rk, hmk, lk⟩ := scale (hw q hq) (Nat.zero_lt_of_lt (hp q hq))
  rw [Nat.div_mul_cancel (dvd.trans hd)] at hmk
  have r := replay (rj.seq rk) a N
  rw [Finset.image_singleton, pow_one] at r
  exact ⟨_, _, r, Finset.mem_image_of_mem _ hmk,
    fun x hx => Finset.mem_image_of_mem _ (rk.sub (hw x hx)), by unfold q at *; omega⟩

-- Lucas 常用情形下只需算商幂，给出只含 m 和因子个数的上界。
theorem lucasCompact {m : ℕ} {Q : Finset ℕ} (hm : 0 < m) (ht : 2 ∈ Q)
    (hk : 2 ≤ Q.card) (hp : ∀ q ∈ Q, 1 < q) (hd : weight Q ∣ m) (a N : ℕ) :
    ∃ W n, Run (fun x y => x*y % N) {a % N} W n ∧ (∀ q ∈ Q, a^(m/q) % N ∈ W) ∧
      n + 1 ≤ (Nat.clog 2 Q.card + 1) * m.log2 := by
  have hne : Q.Nonempty := ⟨2, ht⟩
  obtain ⟨w, j, rj, hw, lj⟩ := heapQuotients hm hne hp hd
  have r := replay rj a N
  rw [Finset.image_singleton, pow_one] at r
  refine ⟨_, _, r, fun x hx => Finset.mem_image_of_mem _ (hw x hx), ?_⟩
  have hq : Q.min' hne = 2 :=
    le_antisymm (Finset.min'_le Q 2 ht) (hp _ (Q.min'_mem hne))
  rw [hq, show Nat.log2 2 = 1 from rfl] at lj
  let d := Nat.clog 2 Q.card
  have dp : 1 ≤ d := by
    by_contra! h
    have cap : Q.card ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
    rw [show d = 0 by omega, pow_zero] at cap
    omega
  have pq := (weightLog (Finset.card_pos.mpr hne) hp).1
  have hr := Nat.div_pos (Nat.le_of_dvd hm hd) pq
  have logs : (m / weight Q).log2 + (weight Q).log2 ≤ m.log2 := by
    rw [Nat.le_log2 hm.ne', pow_add]
    exact (Nat.mul_le_mul (Nat.log2_self_le hr.ne') (Nat.log2_self_le pq.ne')).trans
      (Nat.div_mul_cancel hd).le
  have c := (Finset.card_le_card (bits_range hr le_rfl)).trans (Finset.card_range _).le
  have l := Nat.mul_le_mul_left (d + 1) logs
  have b := Nat.mul_le_mul_right (m / weight Q).log2 (by omega : 2 ≤ d + 1)
  rw [mul_add] at l
  unfold binary at lj
  unfold d at *
  omega

-- 仅判定 Lucas 条件时，因子 2 的单位检验和最后一次平方可合成一次比较。
-- 模数可以是合数，正向消去所需的单位条件不可省略。
theorem lucasTwo {N m : ℕ} (ho : Odd N) (he : 2 ∣ m) (a : ZMod N) :
    (a ^ m = 1 ∧ IsUnit (a ^ (m / 2) - 1)) ↔ a ^ (m / 2) = -1 := by
  have e : a ^ m = (a ^ (m / 2)) ^ 2 := by rw [← pow_mul, Nat.div_mul_cancel he]
  rw [e]
  constructor
  · rintro ⟨h, hu⟩
    apply eq_neg_iff_add_eq_zero.mpr
    apply hu.mul_right_eq_zero.mp
    rw [mul_comm, ← sq_sub_sq, h, one_pow, sub_self]
  · intro h
    rw [h]
    have hu : IsUnit (2 : ZMod N) := by
      simpa using (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr ho)
    exact ⟨by ring, by rw [show (-1 : ZMod N) - 1 = -2 by ring]; exact hu.neg⟩

end LucasFusion

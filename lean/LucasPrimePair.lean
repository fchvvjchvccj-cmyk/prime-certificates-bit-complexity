import LucasFlex

/-! 完整素因子集 {2,17,19} 上的严格分离。下界允许不同因子分别选整商或半商。 -/
namespace LucasPrimePair
open LucasFusion Finset

-- 用数值顺序而非执行顺序编号，回落和重复不会给下界增加额外假设。
def rank (W : Finset ℕ) (b : ℕ) := (W.filter fun z => 1 < z ∧ z ≤ b).card

private theorem cardBound {V W n} (c : Chain V W n) : W.card ≤ V.card + n := by
  induction c with
  | nil => simp
  | step => exact card_insert_le _ _
  | seq _ _ l r => omega

private theorem valid {V W n} (c : Chain V W n) (start : ∀ z ∈ V, 0 < z) :
    (∀ z ∈ W, 0 < z) ∧
    ∀ z ∈ W, z ∉ V → ∃ x ∈ W, ∃ y ∈ W, x ≤ y ∧ x + y = z := by
  induction c with
  | nil => exact ⟨start, fun _ h no => (no h).elim⟩
  | @step v x y hx hy =>
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact Nat.add_pos_left (start _ hx) _
      exact start _ h
    intro z hz no
    have := (mem_insert.mp hz).resolve_right no
    subst z
    rcases le_total x y with le | le
    · exact ⟨_, mem_insert_of_mem hx, _, mem_insert_of_mem hy, le, rfl⟩
    exact ⟨_, mem_insert_of_mem hy, _, mem_insert_of_mem hx, le, add_comm _ _⟩
  | @seq v u w _ _ _ r l ih =>
    obtain ⟨mid,gen⟩ := l start
    obtain ⟨fin,finGen⟩ := ih mid
    refine ⟨fin, ?_⟩
    intro z hz no
    by_cases m : z ∈ u
    · obtain ⟨x,hx,y,hy,e⟩ := gen z m no
      exact ⟨_,r.sub hx,_,r.sub hy,e⟩
    exact finGen z hz m

variable {W : Finset ℕ} {n : ℕ}

private theorem split (c : Chain {1} W n) {z} (hz : z ∈ W) (big : 1 < z) :
    ∃ x ∈ W, ∃ y ∈ W, 0 < x ∧ x ≤ y ∧ x+y = z := by
  obtain ⟨pos,gen⟩ := valid c (by simp)
  obtain ⟨x,hx,y,hy,le,eq⟩ := gen z hz (by simp; omega)
  exact ⟨_,hx,_,hy,pos _ hx,le,eq⟩

private theorem strict {a b} (ha : 0 < a) (hb : b ∈ W) (lt : a < b) :
    rank W a < rank W b := by
  apply card_lt_card
  have sub : (W.filter fun z => 1 < z ∧ z ≤ a) ⊆ (W.filter fun z => 1 < z ∧ z ≤ b) := by
    intro z hz
    simp only [mem_filter] at *
    exact ⟨hz.1,hz.2.1,hz.2.2.trans lt.le⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨b, by simp [hb]; omega, by simp; omega⟩

private theorem budget (c : Chain {1} W n) (b : ℕ) : rank W b ≤ n := by
  have h := cardBound c
  simp only [card_singleton] at h
  have lt : rank W b < W.card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ W)).mpr
      ⟨1, c.sub (mem_singleton_self _), by simp⟩
  omega

-- 相邻两个指定目标之间，至少要占用相应的倍增层数。
theorem jump (c : Chain {1} W n) {a b t : ℕ} (ha : 0 < a)
    (hb : b ∈ W) (h : a * 2^t < b) : rank W a + t < rank W b := by
  induction t generalizing b with
  | zero =>
    simp only [pow_zero, mul_one] at h
    exact strict ha hb h
  | succ t ih =>
    rw [pow_succ, ← mul_assoc] at h
    have hp := Nat.mul_pos ha (Nat.two_pow_pos t)
    obtain ⟨x,_,y,hy,pos,le,eq⟩ := split c hb (by omega)
    have := ih hy (by omega)
    have := strict (a := y) (by omega) hb (by omega)
    omega

private theorem shape (c : Chain {1} W n) {x t : ℕ} (hx : x ∈ W) (ht : rank W x ≤ t) :
    x = 2^t ∨ 4*x ≤ 3*2^t := by
  induction t generalizing x with
  | zero =>
    have pos := (valid c (by simp)).1 x hx
    by_cases h : 1 < x
    · have := strict Nat.one_pos hx h
      omega
    left; simp; omega
  | succ t ih =>
    rw [pow_succ]
    by_cases h : 1 < x
    · obtain ⟨a,ha,b,hb,pos,le,eq⟩ := split c hx h
      have rb := strict (a := b) (by omega) hx (by omega)
      have bound := ih hb (by omega)
      by_cases e : a = b
      · omega
      have ra := strict pos hb (by omega)
      have small : 2*a ≤ 2^t := by
        by_contra! bad
        cases t with
        | zero => omega
        | succ s =>
          rw [pow_succ] at bad
          have := jump c (a := 1) (t := s) Nat.one_pos ha (by rw [one_mul]; omega)
          omega
      omega
    have := Nat.two_pow_pos t
    omega

-- 两种商混用时，唯一未被倍增间距排除的组合是 19u 与 34u。
private theorem mixed (c : Chain {1} W n) {r : ℕ}
    (p : 19*2^r ∈ W) (q : 34*2^r ∈ W) : r+7 ≤ rank W (34*2^r) := by
  let u := 2^r
  have hu : 0 < u := Nat.two_pow_pos _
  change 19*u ∈ W at p
  change 34*u ∈ W at q
  change r+7 ≤ rank W (34*u)
  have high (z : ℕ) (hz : z ∈ W) (h : 16*u < z) : r+5 ≤ rank W z := by
    have := jump c (a := 1) (t := r+4) Nat.one_pos hz (by
      rw [one_mul, pow_add]; change u * 16 < z; omega)
    omega
  obtain ⟨x,hx,y,hy,pos,le,eq⟩ := split c q (by omega)
  have a := high _ p (by omega)
  have b := high _ hy (by omega)
  have d := strict (a := y) (by omega) q (by omega)
  by_contra! bad
  rcases lt_trichotomy y (19*u) with lt | same | gt
  · have := strict (a := y) (by omega) p lt
    have := strict (a := 19*u) (by omega) q (by omega)
    omega
  · have := strict pos hy (by omega)
    have s := shape c hx (show rank W x ≤ r+4 by omega)
    rw [pow_add] at s
    change x = u * 16 ∨ 4*x ≤ 3*(u*16) at s
    omega
  · have := strict (a := 19*u) (by omega) hy gt
    omega

theorem lower (c : Chain {1} W n) {r : ℕ}
    (a : 17*2^r ∈ W ∨ 34*2^r ∈ W) (b : 19*2^r ∈ W ∨ 38*2^r ∈ W)
    (h : 323*2^r ∈ W) : r+11 ≤ n := by
  have hu := Nat.two_pow_pos r
  have cost := budget c (323*2^r)
  have first {z} (hz : z ∈ W) (hz' : 16*2^r < z) : r+5 ≤ rank W z := by
    have := jump c (a := 1) (t := r+4) Nat.one_pos hz (by
      rw [one_mul, pow_add]; norm_num; omega)
    omega
  have last {z} (hz : z ∈ W) (hz' : 32*2^r < z) : r+6 ≤ rank W z := by
    have := jump c (a := 1) (t := r+5) Nat.one_pos hz (by
      rw [one_mul, pow_add]; norm_num; omega)
    omega
  rcases a with a | a <;> rcases b with b | b
  · have := first a (by omega)
    have := strict (a := 17*2^r) (by omega) b (by omega)
    have := jump c (a := 19*2^r) (t := 4) (by omega) h (by norm_num; omega)
    omega
  · have := first a (by omega)
    have := jump c (a := 17*2^r) (t := 1) (by omega) b (by norm_num; omega)
    have := jump c (a := 38*2^r) (t := 3) (by omega) h (by norm_num; omega)
    omega
  · have := mixed c b a
    have := jump c (a := 34*2^r) (t := 3) (by omega) h (by norm_num; omega)
    omega
  · have := last a (by omega)
    have := strict (a := 34*2^r) (by omega) b (by omega)
    have := jump c (a := 38*2^r) (t := 3) (by omega) h (by norm_num; omega)
    omega

-- 先求 u、2u、3u、5u，再把 5u 连续倍增六次，最后加 3u。
theorem upper (r : ℕ) : ∃ W, Chain {1} W (r+10) ∧ 2^r ∈ W ∧
    3*2^r ∈ W ∧ 20*2^r ∈ W ∧ 323*2^r ∈ W := by
  let u := 2^r
  obtain ⟨v,c,get⟩ := ladder (mem_singleton_self (1 : ℕ)) r
  have a : u ∈ v := by simpa [term,u] using get r le_rfl
  have s := c.seq (.step a a)
  have t := s.seq (.step (mem_insert_self _ _) (mem_insert_of_mem a))
  rw [show u+u+u = 3*u by omega] at t
  have f := t.seq (.step (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)))
  rw [show 3*u+(u+u) = 5*u by omega] at f
  obtain ⟨w,g,hg⟩ := ladder (a := 5*u)
    (mem_insert_self _ (insert (3*u) (insert (u+u) v))) 6
  have m : 3*u ∈ w := g.sub (by simp)
  have d : 20*u ∈ w := by
    have := hg 2 (by decide)
    unfold term at this
    convert this using 1; ring
  have e : 320*u ∈ w := by
    have := hg 6 le_rfl
    unfold term at this
    convert this using 1; ring
  have fin := (f.seq g).seq (.step e m)
  rw [show 320*u+3*u = 323*u by omega] at fin
  exact ⟨_,fin,mem_insert_of_mem (g.sub (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem a)))),
    mem_insert_of_mem m,mem_insert_of_mem d,mem_insert_self _ _⟩

def candidate (r : ℕ) := 2*(323*2^r)+1

-- 完整覆盖 p-1 的所有素因子，不预设候选数为素数。
theorem factors {r q : ℕ} (hq : q.Prime) (hd : q ∣ candidate r - 1) :
    q = 2 ∨ q = 17 ∨ q = 19 := by
  have e : candidate r - 1 = 2*(17*(19*2^r)) := by unfold candidate; omega
  rw [e,hq.dvd_mul,hq.dvd_mul,hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp h))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp h))
  exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))

theorem checks {R : Type*} [CommRing R] {u : ℕ} (hu : 0 < u) (a : R)
    (ha : a^(323*u) = -1) :
    (IsUnit (a^(2*(323*u)/17) - 1) ↔ IsUnit (a^(20*u) + a^u)) ∧
    (IsUnit (a^(2*(323*u)/19) - 1) ↔ IsUnit (a^(20*u) + a^(3*u))) := by
  have hh : 0 < 323*u := by omega
  constructor
  · have d : 17 ∣ 323*u := ⟨19*u, by omega⟩
    rw [LucasFlex.shifted (b := u) ha hh (by decide) (by decide) d (Nat.coprime_one_left _),
      show 323*u/17 = 19*u by omega, one_mul, show u+19*u = 20*u by omega]
    simp
  · have d : 19 ∣ 323*u := ⟨17*u, by omega⟩
    rw [LucasFlex.shifted (b := 3*u) ha hh (by decide) (by decide) d (Nat.coprime_one_left _),
      show 323*u/19 = 17*u by omega, one_mul, show 3*u+17*u = 20*u by omega]
    simp

theorem sound (r : ℕ) (a : ZMod (candidate r))
    (h : a^(323*2^r) = -1) (x : IsUnit (a^(20*2^r) + a^(2^r)))
    (y : IsUnit (a^(20*2^r) + a^(3*2^r))) : (candidate r).Prime := by
  have hn : 1 < candidate r := by unfold candidate; have := Nat.two_pow_pos r; omega
  let _ : Fact (1 < candidate r) := ⟨hn⟩
  have odd : Odd (candidate r) := ⟨323*2^r,rfl⟩
  have e : candidate r - 1 = 2*(323*2^r) := by unfold candidate; omega
  have h2 := (lucasTwo odd (dvd_mul_right 2 (323*2^r)) a).mpr
    (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact h)
  obtain ⟨s,t⟩ := checks (Nat.two_pow_pos r) a h
  apply lucas_primality _ a (e.symm ▸ h2.1)
  intro q hq hd
  have u : IsUnit (a ^ ((candidate r - 1) / q) - 1) := by
    rw [e]
    rcases factors hq hd with rfl | rfl | rfl
    · exact h2.2
    · exact s.mpr x
    · exact t.mpr y
  exact sub_ne_zero.mp u.ne_zero


-- 超过理论最大值 5/8 时，链只能保持纯倍增或一次 3/4 的偏离。
private def top (V : Finset ℕ) (s : ℕ) : Prop :=
  (∀ z ∈ V, z = 2^s ∨ 2*z = 2^s ∨ 4*z ≤ 2^s) ∨
  (∀ z ∈ V, 4*z = 3*2^s ∨ 2*z ≤ 2^s) ∨
  (∀ z ∈ V, 8*z ≤ 5*2^s)

private theorem topStep {V s} (c : Chain V W n) (start : top V s) : top W (s+n) := by
  induction c generalizing s with
  | nil => exact start
  | @step v x y hx hy =>
    unfold top at *
    rw [pow_succ]
    rcases start with t | t | t
    · have a := t _ hx
      have b := t _ hy
      by_cases e : x+y = 2^s * 2
      · left
        intro z hz
        rcases mem_insert.mp hz with rfl | old
        · exact .inl e
        have := t _ old
        omega
      by_cases f : 2*(x+y) = 3*2^s
      · right; left
        intro z hz
        rcases mem_insert.mp hz with rfl | old
        · omega
        have := t _ old
        omega
      right; right
      intro z hz
      rcases mem_insert.mp hz with rfl | old
      · omega
      have := t _ old
      omega
    · right
      have a := t _ hx
      have b := t _ hy
      by_cases f : 2*(x+y) = 3*2^s
      · left
        intro z hz
        rcases mem_insert.mp hz with rfl | old
        · omega
        have := t _ old
        omega
      right
      intro z hz
      rcases mem_insert.mp hz with rfl | old
      · omega
      have := t _ old
      omega
    · right; right
      intro z hz
      rcases mem_insert.mp hz with rfl | old
      · have := t _ hx
        have := t _ hy
        omega
      have := t _ old
      omega
  | seq _ _ l r => rw [← add_assoc]; exact r (l start)

-- 只要求生成半指数，已经不能快于平移方案。
theorem optimal (c : Chain {1} W n) {r : ℕ} (h : 323*2^r ∈ W) : r+10 ≤ n := by
  have g := topStep (s := 0) c (by left; simp)
  rw [zero_add] at g
  have hu := Nat.two_pow_pos r
  by_contra! bad
  have e : n = r+9 := by
    have := budget c (323*2^r)
    have := jump c (a := 1) (t := r+8) Nat.one_pos h (by
      rw [one_mul, pow_add]; norm_num; omega)
    omega
  rw [e] at g
  rcases g with t | t | t <;> have a := t _ h <;> rw [pow_add] at a <;> norm_num at a <;> omega

end LucasPrimePair

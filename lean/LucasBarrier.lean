import LucasGap

/-! 当奇部为 2^k+1 且 k 为奇数时，因子 3 的任意平移检验都有位重障碍。
    素性判定可另用二次幂因子，但该判定不保证同一见证为原根。 -/
namespace LucasBarrier
open LucasFusion LucasGap Finset

private theorem evenWt (x : ℕ) : wt (2*x) = wt x := by
  simp [wt, Nat.bitIndices_two_mul]

private theorem oddWt (x : ℕ) : wt (2*x+1) = wt x + 1 := by
  simp [wt, Nat.bitIndices_two_mul_add_one]

private theorem concat (k a b : ℕ) (hb : b < 2^k) :
    wt (2^k*a+b) = wt a + wt b := by
  induction k generalizing b with
  | zero =>
    simp only [pow_zero] at hb
    simp [show b = 0 by omega, show wt 0 = 0 by decide]
  | succ k ih =>
    rw [pow_succ'] at hb ⊢
    have h := ih (b/2) (by omega)
    rw [mul_assoc]
    rcases (show b = 2*(b/2) ∨ b = 2*(b/2)+1 by omega) with e | e
    · conv_lhs => rw [e, ← mul_add, evenWt]
      conv_rhs => rw [e, evenWt]
      exact h
    · conv_lhs => rw [e, ← add_assoc, ← mul_add, oddWt]
      conv_rhs => rw [e, oddWt]
      omega

-- 环绕进位：把高位加回低位，二进制位重不增加。
theorem foldWeight (k x : ℕ) (hk : 0 < k) : wt (x % (2^k-1)) ≤ wt x := by
  let t := 2^k-1
  by_cases small : x < 2^k
  · by_cases h : x < t
    · rw [Nat.mod_eq_of_lt h]
    have e : x = t := by unfold t at *; omega
    change wt (x % t) ≤ wt x
    rw [e,Nat.mod_self,show wt 0 = 0 by decide]
    omega
  let a := x / 2^k
  let b := x % 2^k
  have hb : b < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ha : 0 < a := Nat.div_pos (by omega) (Nat.two_pow_pos _)
  have e : 2^k*a+b = x := Nat.div_add_mod _ _
  have eq : t*a+(a+b) = x := by
    have h : t+1 = 2^k := by unfold t; have := Nat.two_pow_pos k; omega
    rw [← h,add_mul,one_mul] at e
    omega
  have pos : 0 < t*a := Nat.mul_pos (by
    unfold t; have := Nat.one_lt_two_pow hk.ne'; omega) ha
  have f := foldWeight k (a+b) hk
  change wt (x % t) ≤ wt x
  conv_lhs => rw [← eq, Nat.mul_add_mod]
  conv_rhs => rw [← e, concat _ _ _ hb]
  exact f.trans (addWt _ _)
termination_by x
decreasing_by omega

private theorem wtPos {x : ℕ} (h : x ≠ 0) : 0 < wt x := by
  have nz : x.bitIndices ≠ [] := by
    intro e
    have := Nat.sum_map_two_pow_bitIndices x
    rw [e] at this
    simp at this
    omega
  exact List.length_pos_iff.mpr nz

private theorem divWt (a w : ℕ) :
    wt a = wt (a/2^w) + wt (a%2^w) := by
  have h := concat w (a/2^w) (a%2^w) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rwa [Nat.div_add_mod] at h

-- 从 |q*a-q*b-2^w*z| < q 推出相同的高位约束。
private theorem strip {q a b D z : ℕ} (hd : 0 < D)
    (h : q*a < q*b+D*z+q) : q*(a/D) < q*(b/D)+z+q := by
  have lo := Nat.mul_le_mul_left q (Nat.div_mul_le_self a D)
  have hi := Nat.mul_le_mul_left q (show b+1 ≤ b/D*D+D by
    have := Nat.mod_add_div b D
    have := Nat.mod_lt b hd
    rw [mul_comm (b/D)]
    omega)
  rw [← mul_assoc] at lo
  rw [mul_add,mul_one,mul_add,← mul_assoc] at hi
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  rw [mul_add D, mul_add D, mul_comm D (q*(a/D)), mul_comm D (q*(b/D)),mul_comm D q]
  omega

private theorem blocks {q v w : ℕ} (ho : Odd q) (hv : 0 < v) (small : v < q)
    (wide : q ≤ 2^w) (m n a b : ℕ) (fit : w*m ≤ n)
    (lo : q*a < q*b+2^n*v+q) (hi : q*b+2^n*v < q*a+q) :
    m ≤ wt a + wt b := by
  induction m generalizing n a b with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ] at fit
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show w ≤ n by omega)
    rw [pow_add,mul_assoc] at lo hi
    let D := 2^w
    let z := 2^l*v
    have hd : 0 < D := Nat.two_pow_pos _
    have ne : q*(a/D) ≠ q*(b/D)+z := by
      intro e
      have dvd : q ∣ 2^l*v := (Nat.dvd_add_right (dvd_mul_right q (b/D))).mp
        (by change q ∣ q*(b/D)+z; rw [← e]; exact dvd_mul_right _ _)
      have d := ((Nat.coprime_two_right.mpr ho).pow_right l).dvd_of_dvd_mul_left dvd
      exact (not_lt_of_ge (Nat.le_of_dvd hv d)) small
    change q*a < q*b+D*z+q at lo
    change q*b+D*z < q*a+q at hi
    have more : 1 ≤ wt (a%D)+wt (b%D) := by
      by_cases ea : a%D = 0
      · by_cases eb : b%D = 0
        · have fa := Nat.div_add_mod a D
          have fb := Nat.div_add_mod b D
          rw [ea,add_zero] at fa
          rw [eb,add_zero] at fb
          have la : q*a = D*(q*(a/D)) := by rw [mul_left_comm,fa]
          have lb : q*b = D*(q*(b/D)) := by rw [mul_left_comm,fb]
          have hq : q ≤ D := wide
          rw [la,lb] at lo hi
          rcases lt_or_gt_of_ne ne with e | e
          · have aux := Nat.mul_le_mul_left D (show q*(a/D)+1 ≤ q*(b/D)+z by omega)
            rw [mul_add, mul_one, mul_add] at aux
            omega
          have aux := Nat.mul_le_mul_left D (show q*(b/D)+z+1 ≤ q*(a/D) by omega)
          rw [mul_add, mul_one, mul_add] at aux
          omega
        have := wtPos eb
        omega
      have := wtPos ea
      omega
    have right : q*(b/D)+z < q*(a/D)+q := by
      have low := Nat.mul_le_mul_left q (Nat.div_mul_le_self b D)
      have high := Nat.mul_le_mul_left q (show a+1 ≤ a/D*D+D by
        have := Nat.mod_add_div a D
        have := Nat.mod_lt a hd
        rw [mul_comm (a/D)]
        omega)
      rw [← mul_assoc] at low
      rw [mul_add,mul_one,mul_add,← mul_assoc] at high
      apply Nat.lt_of_mul_lt_mul_left (a := D)
      rw [mul_add D, mul_add D, mul_comm D (q*(a/D)), mul_comm D (q*(b/D)),mul_comm D q]
      omega
    have step := ih l (a/D) (b/D) (by omega) (strip hd lo) right
    unfold D at more step
    have := divWt a w
    have := divWt b w
    omega

private theorem wrap {k x y a b q w m : ℕ} (ho : Odd q) (wide : q ≤ 2^w)
    (fit : w*m ≤ k+k) (hx : x < 4^k-1) (hy : y < 4^k-1)
    (lt : a < b) (h : q*x+(4^k-1)*a = q*y+(4^k-1)*b) :
    m ≤ wt x + wt y := by
  let v := b-a
  have hv : 0 < v := by unfold v; omega
  have e : q*x+v = q*y+2^(k+k)*v := by
    rw [show b = a+v by unfold v; omega,mul_add] at h
    have e4 : 2^(k+k) = (4^k-1)+1 := by
      rw [pow_add,← mul_pow]; change 4^k = _; omega
    rw [e4,add_mul,one_mul]
    omega
  have small : v < q := by
    by_contra! bad
    rw [show b = a+v by unfold v; omega,mul_add] at h
    have hq : 0 < q := by obtain ⟨i,e⟩ := ho; omega
    have aux := Nat.mul_le_mul_left (4^k-1) bad
    rw [mul_comm _ q] at aux
    have := (Nat.mul_lt_mul_left hq).mpr hx
    omega
  exact blocks ho hv small wide m (k+k) x y fit (by omega) (by omega)

-- 乘以 2^k-1 后模 4^k-1 折叠，再比较两个余数。倍率 j 不设位长限制。
theorem generalWeight {k r a b j q w m : ℕ} (hk : 0 < k) (hq : 1 < q)
    (ho : Odd q) (wide : q ≤ 2^w) (fit : w*m ≤ k+k) (hj : j.Coprime q)
    (eq : q*a = q*b + j*(2^r*(2^k+1))) :
    m ≤ 2*(wt a + wt b) := by
  let X := 2^k*a+b
  let Y := 2^k*b+a
  let t := 4^k-1
  have h4 : 4^k = 2^k * 2^k := by rw [← mul_pow]; rfl
  have pos : 0 < t := by
    unfold t; have := Nat.one_lt_pow hk.ne' (by decide : 1 < (4:ℕ)); omega
  have e : q*X = q*Y + t*(j*2^r) := by
    have aux : t+1 = 2^k*2^k := by unfold t at *; omega
    unfold X Y
    have h : q*(2^k*a+b)+j*(2^r*(2^k+1)) =
        q*(2^k*b+a)+t*(j*2^r)+j*(2^r*(2^k+1)) := by
      calc
        _ = 2^k*(q*a) + (q*b+j*(2^r*(2^k+1))) := by ring
        _ = 2^k*(q*b+j*(2^r*(2^k+1))) + q*a := by rw [eq]
        _ = q*(2^k*b+a) + (t+1)*(j*2^r) + j*2^r*2^k := by rw [aux]; ring
        _ = _ := by ring
    exact Nat.add_right_cancel h
  have left := Nat.mod_add_div X t
  have right := Nat.mod_add_div Y t
  have steps : q*(X%t) + t*(q*(X/t)) = q*(Y%t) + t*(q*(Y/t)+j*2^r) := by
    rw [mul_add t (q*(Y/t)), mul_left_comm t q, mul_left_comm t q,
      ← mul_add q, left, ← add_assoc, ← mul_add q, right]
    exact e
  have diff : q*(X/t) ≠ q*(Y/t)+j*2^r := by
    have co : (j*2^r).Coprime q := hj.mul_left ((Nat.coprime_two_left.mpr ho).pow_left _)
    intro he
    have dv : q ∣ j*2^r := (Nat.dvd_add_right (dvd_mul_right q (Y/t))).mp
      (by rw [← he]; exact dvd_mul_right _ _)
    have := co.symm.eq_one_of_dvd dv
    omega
  have low : m ≤ wt (X%t) + wt (Y%t) := by
    have hx := Nat.mod_lt X pos
    have hy := Nat.mod_lt Y pos
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact wrap ho wide fit hx hy lt steps
    rw [add_comm]
    exact wrap ho wide fit hy hx gt steps.symm
  have f (z : ℕ) : wt (z%t) ≤ wt z := by
    have ft : t = 2^(k+k)-1 := by unfold t; rw [pow_add,h4]
    rw [ft]
    exact foldWeight _ _ (by omega)
  have sh (z : ℕ) : wt (2^k*z) = wt z := by
    simpa [show wt 0 = 0 by decide] using concat k z 0 (Nat.two_pow_pos k)
  have fa := (f X).trans (addWt (2^k*a) b)
  have fb := (f Y).trans (addWt (2^k*b) a)
  rw [sh] at fa fb
  omega

theorem obstruction {k r a b j : ℕ} (hk : 0 < k) (hj : j.Coprime 3)
    (eq : 3*a = 3*b + j*(2^r*(2^k+1))) :
    k ≤ 2*(wt a + wt b) :=
  generalWeight hk (by decide : 1 < 3) (by decide) (w := 2) (by decide) (by omega) hj eq

def half (r k : ℕ) := 2^r*(2^k+1)
def candidate (r k : ℕ) := 2*half r k+1

theorem three {k : ℕ} (hk : Odd k) (r : ℕ) : 3 ∣ half r k := by
  obtain ⟨m,rfl⟩ := hk
  apply dvd_mul_of_dvd_right
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

-- 零代表常数 1。原商、半商、任意互素倍率和非负平移都在此模型内。
def covers (W : Finset ℕ) (r k : ℕ) (q : ℕ := 3) :=
  half r k ∈ W ∧ ∃ a ∈ W, ∃ b ∈ insert 0 W, ∃ j : ℕ,
    j.Coprime q ∧ a = b+j*(half r k/q)

theorem generalLower {k r t n q w : ℕ} {W : Finset ℕ} (hk : 0 < k) (hq : 1 < q)
    (ho : Odd q) (hd : q ∣ half r k) (wide : q ≤ 2^w) (ht : w*2^t ≤ k+k)
    (c : Chain {1} W n) (hc : covers W r k q) : 5*(r+k)+t ≤ 5*n+2 := by
  obtain ⟨hh,a,ha,b,hb,j,hj,eq⟩ := hc
  have e : q*a = q*b + j*half r k := by
    rw [eq,mul_add,mul_left_comm q j,Nat.mul_div_cancel' hd]
  have obs := generalWeight (r := r) hk hq ho wide ht hj e
  have u := weightBound c hh ha
  have v : half r k ^ 5 * wt b ≤ 32^n := by
    rcases mem_insert.mp hb with rfl | h
    · simp [show wt 0 = 0 by decide]
    exact weightBound c hh h
  have base : 2^(r+k) ≤ half r k := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h : 2^(5*(r+k)+t) ≤ 2^(5*n+2) := by
    rw [pow_add, mul_comm 5 (r+k), pow_mul 2 (r+k) 5, pow_add 2 (5*n) 2, pow_mul 2 5 n]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left base 5) obs).trans
    rw [← mul_assoc, mul_comm (half r k ^ 5) 2, mul_assoc, mul_add]
    change 2*(half r k ^ 5 * wt a + half r k ^ 5 * wt b) ≤ 32^n * 4
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem lower {k r t n : ℕ} {W : Finset ℕ} (hk : Odd k) (ht : 2^t ≤ k)
    (c : Chain {1} W n) (hc : covers W r k) : 5*(r+k)+t ≤ 5*n+2 :=
  generalLower (w := 2) (by have := Nat.two_pow_pos t; omega)
    (by decide : 1 < 3) (by decide) (three hk r) (by decide) (by omega) c hc

theorem halfUpper (r k : ℕ) :
    ∃ W, Chain {1} W (r+k+1) ∧ half r k ∈ W := by
  obtain ⟨v,c,get⟩ := ladder (mem_singleton_self (1 : ℕ)) (r+k)
  have a : 2^(r+k) ∈ v := by simpa [term] using get (r+k) le_rfl
  have b : 2^r ∈ v := by simpa [term] using get r (by omega)
  have s := c.seq (.step a b)
  rw [pow_add, show 2^r*2^k+2^r = half r k by unfold half; ring] at s
  exact ⟨_,s,mem_insert_self _ _⟩

-- 只给素性判定使用。这里不要求给定底数具有完整乘法阶。
theorem proth {r d N : ℕ} (hd : 0 < d) (small : d < 2^(r+1))
    (he : N = 2*(2^r*d)+1) (a : ZMod N) (h : a^(2^r*d) = -1) : N.Prime := by
  have hp := Nat.mul_pos (Nat.two_pow_pos r) hd
  let p := N.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have dp : p ∣ N := Nat.minFac_dvd _
  have p2 : 2 < p := by
    have := pp.two_le
    by_contra! bad
    have : 2 ∣ N := by rwa [show 2 = p by omega]
    omega
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact (2 < p) := ⟨p2⟩
  let f := ZMod.castHom dp (ZMod p)
  let y := f a ^ d
  have hy : y^(2^r) = -1 := by
    unfold y
    rw [← pow_mul, mul_comm d, ← map_pow, h, map_neg, map_one]
  have yn : y ≠ 0 := by
    intro e
    rw [e,zero_pow (Nat.two_pow_pos r).ne'] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  have dv : orderOf y ∣ 2^(r+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ,pow_mul,hy,neg_sq,one_pow]
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have exactOrder : orderOf y = 2^(r+1) := by
    by_cases e : j ≤ r
    · have no : orderOf y ∣ 2^r := by rw [eq]; exact Nat.pow_dvd_pow 2 e
      exact (ZMod.neg_one_ne_one (n := p) (hy.symm.trans (orderOf_dvd_iff_pow_eq_one.mp no))).elim
    rwa [show j = r+1 by omega] at eq
  have dvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one yn)
  rw [exactOrder] at dvd
  have le := Nat.le_of_dvd (by omega : 0 < p-1) dvd
  have lt : N < p^2 := by
    have aux : N = 2^(r+1)*d+1 := by rw [he,pow_succ']; ring
    have mul := Nat.mul_le_mul (show 2^(r+1) ≤ p-1 by omega) (show d ≤ p-1 by omega)
    have sq : (p-1)*(p-1)+1 < p^2 := by
      have : p = p-1+1 := by omega
      nlinarith
    omega
  by_contra bad
  exact (not_lt_of_ge (Nat.minFac_sq_le_self (by omega) bad)) lt

theorem decision {r k : ℕ} (hr : k ≤ r) (hk : 0 < k) :
    (candidate r k).Prime ↔ ∃ a : ZMod (candidate r k), a ^ half r k = -1 := by
  let N := candidate r k
  have pos : 0 < half r k := by unfold half; positivity
  have hn : 1 < N := by unfold N candidate; omega
  constructor
  · intro hp
    let _ : Fact N.Prime := ⟨hp⟩
    obtain ⟨a,one,all⟩ := (lucas_primality_iff N).mp hp
    have eq : N-1 = 2*half r k := by unfold N candidate; omega
    have no := all 2 Nat.prime_two (by rw [eq]; exact dvd_mul_right _ _)
    rw [eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at no
    rw [eq] at one
    have odd : Odd N := ⟨half r k,rfl⟩
    have test := lucasTwo odd (dvd_mul_right 2 (half r k)) a
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at test
    exact ⟨a,test.mp ⟨one, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr no)⟩⟩
  · rintro ⟨a,h⟩
    have sm : 2^k+1 < 2^(r+1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have := Nat.one_lt_two_pow hk.ne'
      rw [pow_succ]
      omega
    exact proth (by positivity) sm rfl a h


def K (l : ℕ) := 2*2^l+1

-- 一条星形加法链每次用最后一项加上任意一个已得项。
inductive Star : Finset ℕ → ℕ → ℕ → Prop where
  | start : Star {1} 1 0
  | step {V x n b} : Star V x n → b ∈ V → Star (insert (x+b) V) (x+b) (n+1)

private theorem starFacts {V x n} (s : Star V x n) :
    1 ∈ V ∧ x ∈ V ∧ ∀ b ∈ V, 0 < b := by
  induction s with
  | start => simp
  | step _ hb ih =>
    refine ⟨mem_insert_of_mem ih.1, mem_insert_self _ _, ?_⟩
    intro b h
    rcases mem_insert.mp h with rfl | h
    · exact Nat.add_pos_right _ (ih.2.2 _ hb)
    exact ih.2.2 _ h

theorem starBinary (m l : ℕ) (pos : 0 < m) (bound : m < 2^(l+1)) :
    ∃ V n, Star V m n ∧ n ≤ 2*l := by
  induction l generalizing m with
  | zero =>
    norm_num at bound
    rw [show m = 1 by omega]
    exact ⟨_,_,.start,by decide⟩
  | succ l ih =>
    by_cases h : m = 1
    · subst m
      exact ⟨_,_,.start,by omega⟩
    rw [pow_succ 2 (l+1)] at bound
    obtain ⟨V,n,s,b⟩ := ih (m/2) (by omega) (by omega)
    have d := s.step (starFacts s).2.1
    rcases (show m = m/2+m/2 ∨ m = m/2+m/2+1 by omega) with e | e
    · rw [e]; exact ⟨_,_,d,by omega⟩
    rw [e]
    exact ⟨_,_,d.step (mem_insert_of_mem (starFacts s).1),by omega⟩

-- R(m) 是 m 个四进制的 1。拼接两个串只需左移和一次加法。
def R : ℕ → ℕ
  | 0 => 0
  | m+1 => 4 * R m + 1

theorem geom (m : ℕ) : 3 * R m + 1 = 2^(2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [R, Nat.mul_succ 2 m,pow_add,← ih]
    ring

theorem concatR (x b : ℕ) : R (x+b) = R x * 2^(2*b) + R b := by
  have h := geom (x+b)
  rw [mul_add,pow_add,← geom,← geom] at h
  rw [← geom]
  nlinarith

theorem liftStar {V m n u U} (s : Star V m n) (hu : u ∈ U) :
    ∃ W, Chain U W (2*m-2+n) ∧ (∀ i ∈ V, u*R i ∈ W) ∧ (1 < m → 4*u ∈ W) := by
  induction s with
  | start =>
    refine ⟨U,.nil _,?_,by omega⟩
    intro i hi
    rw [mem_singleton.mp hi,show R 1 = 1 by rfl,mul_one]
    exact hu
  | @step V x n b s hb ih =>
    obtain ⟨w,c,all,four⟩ := ih
    obtain ⟨_,mem,pos⟩ := starFacts s
    have hx := pos _ mem
    have pb := pos _ hb
    obtain ⟨z,d,get⟩ := ladder (all _ mem) (2*b)
    have e := (c.seq d).seq (.step (get _ le_rfl) (d.sub (all _ hb)))
    rw [show 2*x-2+n+2*b+1 = 2*(x+b)-2+(n+1) by omega] at e
    refine ⟨_,e,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · rw [show u*R (x+b) = term (u*R x) (2*b)+u*R b by rw [term,concatR]; ring]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (d.sub (all _ h))
    intro _
    by_cases big : 1 < x
    · exact mem_insert_of_mem (d.sub (four big))
    have e4 := get 2 (by omega)
    rw [term, show x = 1 by omega,show R 1 = 1 by rfl,mul_one, mul_comm] at e4
    exact mem_insert_of_mem e4

def P (m : ℕ) := 2*R m+1

theorem factor (m : ℕ) : 2^(2*m+1)+1 = 3*P m := by
  rw [pow_succ,← geom,P]
  ring

-- 半指数及因子 3 的商。另一个因子 P 的指数差 4u-u 不再需要模乘。
theorem starUpper {V m n} (s : Star V m n) (r : ℕ) :
    ∃ W, Chain {1} W (r+(2*m+1)+1+n) ∧ half r (2*m+1) ∈ W ∧
      2^r * P m ∈ W ∧ 2^r ∈ W ∧ (1 < m → 4*2^r ∈ W) := by
  let u := 2^r
  obtain ⟨v,c,get⟩ := ladder (mem_singleton_self (1 : ℕ)) r
  have hu : u ∈ v := by simpa [term,u] using get _ le_rfl
  obtain ⟨w,d,all,four⟩ := liftStar s hu
  obtain ⟨_,hm,pos⟩ := starFacts s
  have pm := pos _ hm
  have hx := all _ hm
  have a := (c.seq d).seq (.step hx hx)
  have b := a.seq (.step (mem_insert_self _ _) (mem_insert_of_mem (d.sub hu)))
  rw [show u*R m+u*R m+u = u*P m by unfold P; ring] at b
  have e := b.seq (.step (mem_insert_self _ _) (mem_insert_self _ _))
  have f := e.seq (.step (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)))
  rw [show u*P m+u*P m+u*P m = half r (2*m+1) by rw [half,factor]; unfold u; ring,
    show r+(2*m-2+n)+1+1+1+1 = r+(2*m+1)+1+n by omega] at f
  have keep : ∀ z ∈ w, z ∈ insert (half r (2*m+1))
      (insert (u*P m+u*P m) (insert (u*P m) (insert (u*R m+u*R m) w))) :=
    fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
  exact ⟨_,f,mem_insert_self _ _,mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
    keep _ (d.sub hu),fun h => keep _ (four h)⟩

-- 统一的无界差比较两种不同任务：半指数素性证书与给定底数额外覆盖因子 3。
theorem separation (B : ℕ) :
    ∃ k, Odd k ∧ ∀ r ≥ k,
      ((candidate r k).Prime ↔ ∃ a : ZMod (candidate r k), a ^ half r k = -1) ∧
      (∃ W, Chain {1} W (r+k+1) ∧ half r k ∈ W) ∧
      ∀ V n, Chain {1} V n → covers V r k → r+k+1+B ≤ n := by
  let l := 5*B+6
  have odd : Odd (K l) := ⟨2^l,rfl⟩
  have pos : 0 < K l := by unfold K; omega
  refine ⟨K l,odd,fun r hr => ⟨decision hr pos,halfUpper _ _,?_⟩⟩
  intro V n c cov
  have h := lower odd (t := l+1) (by rw [pow_succ']; unfold K; omega) c cov
  unfold l at *
  omega


-- 完整覆盖包括每个不同的奇素因子，并始终保留半指数。
def full (W : Finset ℕ) (r k : ℕ) :=
  half r k ∈ W ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2*half r k → covers W r k q

private theorem factors {m q r : ℕ} (hp : (P m).Prime) (hq : q.Prime)
    (hd : q ∣ 2*half r (2*m+1)) : q = 2 ∨ q = 3 ∨ q = P m := by
  rw [half,factor,hq.dvd_mul,hq.dvd_mul,hq.dvd_mul] at hd
  rcases hd with h | h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h))
  exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))

theorem fullUpper {m l : ℕ} (hm : 1 < m) (bound : m < 2^(l+1)) (hp : (P m).Prime)
    (r : ℕ) : ∃ W n, Chain {1} W n ∧ full W r (2*m+1) ∧ n ≤ r+(2*m+1)+1+2*l := by
  obtain ⟨_,n,s,b⟩ := starBinary m l (by omega) bound
  obtain ⟨w,c,hh,hd,hu,h4⟩ := starUpper s r
  refine ⟨w,_,c,⟨hh,?_⟩,by omega⟩
  intro q hq ne dv
  rcases (factors hp hq dv).resolve_left ne with rfl | rfl
  · refine ⟨hh,_,hd,0,mem_insert_self _ _,1,by decide,?_⟩
    rw [half,factor,mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 3),one_mul,zero_add]
  refine ⟨hh,_,h4 hm,_,mem_insert_of_mem hu,1,Nat.coprime_one_left _,?_⟩
  rw [half,factor,← mul_assoc,Nat.mul_div_cancel _ hp.pos,one_mul]
  omega

theorem fullLower {k r t n : ℕ} {W : Finset ℕ} (hk : Odd k) (ht : 2^t ≤ k)
    (c : Chain {1} W n) (h : full W r k) : 5*(r+k)+t ≤ 5*n+2 :=
  lower hk ht c (h.2 3 (by decide) (by decide) (dvd_mul_of_dvd_right (three hk r) _))

-- 不使用 Proth 的大小条件，直接核对同一个底数的全部 Lucas 要求。
theorem sound {m r : ℕ} (hp : (P m).Prime) (a : ZMod (candidate r (2*m+1)))
    (h : a ^ half r (2*m+1) = -1)
    (t : IsUnit (a ^ (2^r*P m) + 1))
    (p : IsUnit (a ^ (4*2^r) + a ^ (2^r))) : (candidate r (2*m+1)).Prime := by
  let N := candidate r (2*m+1)
  let H := half r (2*m+1)
  have he : N-1 = 2*H := by unfold N candidate H; omega
  have pos : 0 < H := by unfold H half; positivity
  have odd : Odd N := ⟨H,rfl⟩
  have hn : 1 < N := by omega
  let _ : Fact (1 < N) := ⟨hn⟩
  have two := lucasTwo odd (dvd_mul_right 2 H) a
  have h2 := two.mpr (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact h)
  apply lucas_primality _ a (he.symm ▸ h2.1)
  intro q hq hd
  rw [he] at hd ⊢
  have unit : IsUnit (a^(2*H/q)-1) := by
    rcases factors hp hq hd with rfl | rfl | rfl
    · exact h2.2
    · have eq : H/3 = 2^r*P m := by
        rw [show H = 3*(2^r*P m) by unfold H half; rw [factor,mul_left_comm],
            Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      rw [LucasFlex.shifted (b := 0) h pos (by decide : 1 < 3) (by decide)
        (three (show Odd (2*m+1) from ⟨m,rfl⟩) r) (Nat.coprime_one_left _),eq]
      simpa using t
    · have e : H = (2^r*3)*P m := by unfold H half; rw [factor,mul_assoc]
      have eq : H/P m = 2^r*3 := by rw [e,Nat.mul_div_cancel _ hp.pos]
      have dv : P m ∣ H := ⟨_,e.trans (mul_comm _ _)⟩
      have op : Odd (P m) := ⟨R m,rfl⟩
      rw [LucasFlex.shifted (b := 2^r) h pos hp.one_lt op dv (Nat.coprime_one_left _),
        eq,one_mul,show 2^r+2^r*3 = 4*2^r by omega]
      simpa using p
  exact sub_ne_zero.mp unit.ne_zero


-- 若 P 为素数，则同底数完整覆盖的最优成本被两个对数级附加项夹住。
theorem tight {m l : ℕ} (hm : 1 < m) (low : 2^l ≤ m) (high : m < 2^(l+1))
    (hp : (P m).Prime) (r : ℕ) :
    (∃ W n, Chain {1} W n ∧ full W r (2*m+1) ∧ n ≤ r+(2*m+1)+1+2*l) ∧
    ∀ W n, Chain {1} W n → full W r (2*m+1) → 5*(r+(2*m+1))+(l+1) ≤ 5*n+2 := by
  refine ⟨fullUpper hm high hp r,?_⟩
  intro W n c f
  exact fullLower (show Odd (2*m+1) from ⟨m,rfl⟩) (by rw [pow_succ']; omega) c f

-- 不需要余因子 P 为素数。任一完整平移链都必须覆盖素因子 3。
theorem fullSeparation (B : ℕ) :
    ∃ k, Odd k ∧ ∀ r ≥ k,
      ((candidate r k).Prime ↔ ∃ a : ZMod (candidate r k), a ^ half r k = -1) ∧
      (∃ W, Chain {1} W (r+k+1) ∧ half r k ∈ W) ∧
      ∀ V n, Chain {1} V n → full V r k → r+k+1+B ≤ n := by
  obtain ⟨k,odd,h⟩ := separation B
  refine ⟨k,odd,?_⟩
  intro r hr
  obtain ⟨decideN,fast,slow⟩ := h r hr
  refine ⟨decideN,fast,?_⟩
  intro V n c f
  exact slow V n c (f.2 3 (by decide) (by decide) (dvd_mul_of_dvd_right (three odd r) _))

end LucasBarrier

import LucasLocal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! 同一输入块和输出块内的碰撞。一次性分析整段 e 次幂，
    不要求输出选标准剩余，不对中间幂的输入分布作任何假设。 -/

namespace BitRace.EF.Criterion.LucasDiff

open Polynomial Finset Sweep LucasSweep LucasCut

variable {p e M G B K N m : ℕ} {W : RelationAt (bits K)}

section Field

variable [Fact p.Prime]

noncomputable def diff (d a : ZMod p) (e : ℕ) : (ZMod p)[X] :=
  (X + C d)^e - X^e - C a

private theorem nonzero {d : ZMod p} (a : ZMod p) (hd : d ≠ 0)
    (he : 2 ≤ e) (hc : (e : ZMod p) ≠ 0) : diff d a e ≠ 0 := by
  intro h
  have hz := congrArg (fun f : (ZMod p)[X] => (derivative f).eval 0) h
  simp [diff,derivative_pow,zero_pow (by omega : e-1 ≠ 0),hc,hd] at hz

private theorem degree (d a : ZMod p) (he : 2 ≤ e) : (diff d a e).natDegree ≤ e-1 := by
  have hm := (monic_X_add_C d).pow e
  have hn := (monic_X (R := ZMod p)).pow e
  have hd : ((X + C d)^e).degree = (e : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero,natDegree_pow,natDegree_X_add_C,mul_one]
  have hl := degree_sub_lt_left (hd.trans (degree_X_pow e).symm) hm.ne_zero
    (hm.leadingCoeff.trans hn.leadingCoeff.symm)
  rw [hd] at hl
  have ht : ((X+C d)^e - X^e).natDegree ≤ e-1 := by
    by_cases h : (X+C d)^e - X^e = 0
    · simp [h]
    · have := (natDegree_lt_iff_degree_lt h).mpr hl
      omega
  exact (natDegree_sub_le _ _).trans (max_le ht (by simp))

private def small (p M : ℕ) : Finset (ZMod p) :=
  (range M).image (fun x : ℕ => (x : ZMod p)) ∪ (range M).image (fun x : ℕ => -(x : ZMod p))

private theorem count_small : #(small p M) ≤ 2*M := by
  unfold small
  exact (card_union_le _ _).trans (by
    rw [two_mul]
    simpa using Nat.add_le_add (card_image_le (s := range M) (f := fun x : ℕ => (x : ZMod p)))
      (card_image_le (s := range M) (f := fun x : ℕ => -(x : ZMod p))))

private theorem near {x y : ℕ} (hm : 0 < M) (h : x/M = y/M) :
    (y : ZMod p) - x ∈ small p M := by
  have hx := Nat.mod_add_div x M
  rw [h] at hx
  have hy := Nat.mod_add_div y M
  have := Nat.mod_lt x hm
  have := Nat.mod_lt y hm
  rcases le_total x y with hxy|hyx
  · exact mem_union_left _ (mem_image.mpr ⟨y-x,mem_range.mpr (by omega),Nat.cast_sub hxy⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨x-y,mem_range.mpr (by omega),by
      rw [Nat.cast_sub hyx,neg_sub]⟩)

def key (M : ℕ) (z : ℕ → ℕ) (x : ℕ) := (x/M,z x/M)

def off (s : Finset ℕ) (z : ℕ → ℕ) (M : ℕ) :=
  (s ×ˢ s).filter (fun t => key M z t.1 = key M z t.2 ∧ t.1 ≠ t.2)

private def delta (p : ℕ) (z : ℕ → ℕ) (t : ℕ × ℕ) : ZMod p × ZMod p :=
  ((t.2 : ZMod p)-t.1,(z t.2 : ZMod p)-z t.1)

/-- 每个剩余类允许任取一个代表，不同输入的剩余类须互异。 -/
theorem collisions_inj (s : Finset ℕ)
    (inj : ∀ x y : ℕ, x ∈ s → y ∈ s → (x : ZMod p) = y → x = y) (hm : 0 < M)
    (he : 2 ≤ e) (hc : (e : ZMod p) ≠ 0) (R : ZMod p) (z : ℕ → ℕ)
    (hz : ∀ x ∈ s, R*z x = (x : ZMod p)^e) :
    #(off s z M) ≤ (e-1)*(2*M)^2 := by
  have maps : ∀ t ∈ off s z M, delta p z t ∈ small p M ×ˢ small p M := by
    intro t ht
    have hk := (mem_filter.mp ht).2.1
    exact mem_product.mpr ⟨near hm (congrArg Prod.fst hk),near hm (congrArg Prod.snd hk)⟩
  apply le_trans (card_le_mul_card_image_of_maps_to maps (e-1) ?_)
  · rw [card_product,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul count_small count_small)
  rintro ⟨d,a⟩ _
  let t := (off s z M).filter (fun u => delta p z u = (d,a))
  have facts (u : ℕ × ℕ) (hu : u ∈ t) :
      u.1 ∈ s ∧ u.2 ∈ s ∧ u.1 ≠ u.2 ∧
      (u.2 : ZMod p)-u.1 = d ∧ (z u.2 : ZMod p)-z u.1 = a := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hu
    obtain ⟨hb,_,hn⟩ := mem_filter.mp hl
    exact ⟨(mem_product.mp hb).1,(mem_product.mp hb).2,hn,congrArg Prod.fst hr,congrArg Prod.snd hr⟩
  let f := diff d (R*a) e
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    ((card_roots' f).trans (degree d (R*a) he)))
  apply card_le_card_of_injOn (fun u => (u.1 : ZMod p))
  · intro u hu
    obtain ⟨hx,hy,hn,hd,ha⟩ := facts u hu
    have h : d ≠ 0 := by
      intro hh
      exact hn (inj _ _ hx hy (sub_eq_zero.mp (hd.trans hh)).symm)
    rw [mem_coe,Multiset.mem_toFinset,mem_roots (nonzero (R*a) h he hc)]
    have hy' : (u.1 : ZMod p)+d = u.2 := by rw [← hd]; ring
    simp only [IsRoot.def,diff,eval_sub,eval_pow,eval_add,eval_X,eval_C,hy']
    rw [← ha,mul_sub,hz _ hy,hz _ hx,sub_self]
  · intro u hu v hv eq
    obtain ⟨hx,hy,_,hd,_⟩ := facts u hu
    obtain ⟨hx',hy',_,hd',_⟩ := facts v hv
    have hxv := inj _ _ hx hx' eq
    rw [hxv] at hd
    exact Prod.ext hxv (inj _ _ hy hy' (sub_left_inj.mp (hd.trans hd'.symm)))

/-- 同一非零输入差和同一输出差对应至多 e−1 个有序对。 -/
theorem collisions (s : Finset ℕ) (hs : ∀ x ∈ s, x < p) (hm : 0 < M)
    (he : 2 ≤ e) (hc : (e : ZMod p) ≠ 0) (R : ZMod p) (z : ℕ → ℕ)
    (hz : ∀ x ∈ s, R*z x = (x : ZMod p)^e) :
    #(off s z M) ≤ (e-1)*(2*M)^2 :=
  collisions_inj s (fun x y hx hy h =>
    ((ZMod.natCast_eq_natCast_iff x y p).mp h).eq_of_lt_of_lt (hs x hx) (hs y hy))
    hm he hc R z hz

end Field

/-- 按高位对分桶。对角项单独至多占输入数，其余有序对只计一次。 -/
theorem energy (s : Finset ℕ) (z : ℕ → ℕ) (M : ℕ) :
    #s ^ 2 ≤ #(s.image (key M z)) * (#s + #(off s z M)) := by
  let ks := s.image (key M z)
  let f := fun k => s.filter (fun x => key M z x = k)
  let pairs := fun k => f k ×ˢ f k
  have sum : #s = ∑ k ∈ ks, #(f k) :=
    card_eq_sum_card_fiberwise (f := key M z) (by intro x hx; exact mem_image_of_mem _ hx)
  have cs := sum_mul_sq_le_sq_mul_sq ks (fun _ => (1 : ℕ)) (fun k => #(f k))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← sum] at cs
  apply le_trans cs
  apply Nat.mul_le_mul_left
  have dis : (↑ks : Set (ℕ × ℕ)).PairwiseDisjoint pairs := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro t ht hu
    exact ne (((mem_filter.mp (mem_product.mp ht).1).2).symm.trans
      (mem_filter.mp (mem_product.mp hu).1).2)
  have eq : #(ks.biUnion pairs) = ∑ k ∈ ks, #(f k)^2 := by
    rw [card_biUnion dis]
    simp only [pairs,card_product,sq]
  rw [← eq]
  have ht : ks.biUnion pairs ⊆ s.image (fun x => (x,x)) ∪ off s z M := by
    intro t ht
    obtain ⟨k,_,h⟩ := mem_biUnion.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hx,he⟩ := mem_filter.mp ha
    obtain ⟨hy,hf⟩ := mem_filter.mp hb
    by_cases hs : t.1 = t.2
    · exact mem_union_left _ (mem_image.mpr ⟨_,hx,Prod.ext rfl hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he.trans hf.symm,hs⟩)
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

/-- 从每个高位对中取一个代表，送入原有的传递容量接口。 -/
theorem buckets (d : Codec K) (cap : Capacity W m B) (hm : m ≤ N)
    (hR : 4*p ≤ (2^K)^N) (s : Finset ℕ) (z : ℕ → ℕ)
    (hs : ∀ x ∈ s, x < G*(2^K)^m)
    (hz : ∀ x ∈ s, z x < 2*p ∧ W (ready d N x p) (ready d N (z x) p)) :
    #(s.image (key ((2^K)^m) z)) ≤ B*G := by
  let M := (2^K)^m
  let ks := s.image (key M z)
  have maps : ∀ k ∈ ks, k.1 ∈ range G := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (hs x hx))
  rw [← card_range G]
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) maps
  intro g _
  let t := ks.filter (fun k => k.1 = g)
  let f := t.equivFin.symm
  have rep (i : Fin (#t)) : ∃ x ∈ s, key M z x = (f i).val :=
    mem_image.mp (mem_filter.mp (f i).property).1
  choose x hx pair using rep
  have lo (i : Fin (#t)) : x i / M = g :=
    (congrArg Prod.fst (pair i)).trans (mem_filter.mp (f i).property).2
  have high (i : Fin (#t)) : z (x i)/M < (2^K)^(N-m) := by
    unfold M
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel hm]
    have := (hz _ (hx i)).1
    omega
  apply cap (fun i => ready d N (x i) p) (fun i => ready d N (z (x i)) p)
    (ready d (N-m) g (p/M)) _ _ (fun i => (hz _ (hx i)).2)
  · intro i
    rw [dropReady,lo]
  · intro i j h
    simp only [dropReady] at h
    have eq := ready_inj d (high i) (high j) h
    apply f.injective
    apply Subtype.ext
    rw [← pair,← pair]
    exact Prod.ext ((lo i).trans (lo j).symm) eq


/-- 任取 G 个完整的低位块。R^(e−1) 乘输出，恰好消去蒙哥马利缩放。 -/
theorem inequality (d : Codec K) (cap : Capacity W m B) (hm : m ≤ N)
    (hp : p.Prime) (ho : Odd p) (hR : 4*p ≤ (2^K)^N)
    (he : 2 ≤ e) (hc : e.Coprime p) (hg : G*(2^K)^m ≤ p)
    (ok : Powers W d N p e) :
    (G*(2^K)^m)^2 ≤ B*G*(G*(2^K)^m+(e-1)*(2*(2^K)^m)^2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := (2^K)^N
  let s := range (G*(2^K)^m)
  have hr : R.Coprime p := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hr hp.one_lt
  have inv : 1 ≡ R*a [MOD p] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt,ha]
  have hs (x : ℕ) (hx : x ∈ s) : x < p := (mem_range.mp hx).trans_le hg
  have exists_z (x : ℕ) : ∃ z, x ∈ s →
      z < 2*p ∧ W (ready d N x p) (ready d N z p) ∧
        (R : ZMod p)^(e-1)*z = (x : ZMod p)^e := by
    by_cases hx : x ∈ s
    · have raw : x ≡ R*(a*x) [MOD p] := by
        simpa only [one_mul,mul_assoc] using inv.mul_right x
      obtain ⟨z,hz,hez,hw⟩ := ok x _ (by have := hs x hx; omega) raw
      refine ⟨z,fun _ => ⟨hz,hw,?_⟩⟩
      have h : R^(e-1)*z ≡ x^e [MOD p] := by
        apply ((hez.mul_left (R^(e-1)))).trans
        change R^(e-1)*(R*(a*x)^e) ≡ x^e [MOD p]
        rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e),← mul_pow]
        exact (raw.pow e).symm
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    · exact ⟨0,by simp [hx]⟩
  choose z hz using exists_z
  have nh : (e : ZMod p) ≠ 0 := fun h =>
    hp.ne_one (hc.symm.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff e p).mp h))
  have h₁ := collisions s hs (show 0 < (2^K)^m by positivity) he nh
    ((R : ZMod p)^(e-1)) z (fun x hx => (hz x hx).2.2)
  have h₂ := buckets d cap hm hR s z (G := G) (fun _ hx => mem_range.mp hx)
    (fun x hx => ⟨(hz x hx).1,(hz x hx).2.1⟩)
  have h := (energy s z ((2^K)^m)).trans
    (Nat.mul_le_mul h₂ (Nat.add_le_add_left h₁ _))
  simpa only [s,card_range] using h

/-- 恰取 M/2 个整块，不需要舍入最后的残块。 -/
private theorem cancel (hm : M=2*G) (hg : 0 < G)
    (h : (G*M)^2 ≤ B*G*(G*M+(e-1)*(2*M)^2)) :
    M ≤ B*(1+8*(e-1)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < G*(G*M) by rw [hm]; positivity)
  rw [hm] at *
  convert h using 1 <;> ring

/-- p 为奇素数。只交付段尾的连续 L 次平方也要传递至少 K*m−L−2 位。 -/
theorem transfer {L b : ℕ} (d : Codec K) (cap : Capacity W m (2^b)) (hm : m ≤ N)
    (hp : p.Prime) (ho : Odd p) (hR : 4*p ≤ (2^K)^N)
    (hl : 1 ≤ L) (fit : ((2^K)^m)^2 ≤ 2*p) (ok : Powers W d N p (2^L)) :
    K*m ≤ b+L+2 := by
  by_cases h₀ : K*m = 0
  · omega
  let G := 2^(K*m-1)
  have ha : (2^K)^m = 2*G := by
    rw [← pow_mul,show K*m = K*m-1+1 by omega,pow_succ',show 2^(K*m-1) = G by rfl]
  have hg : G*(2^K)^m ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,← ha,← sq]
    exact fit
  have he : 2 ≤ 2^L := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have h := cancel ha (show 0 < G by unfold G; positivity)
    (inequality d cap hm hp ho hR he ((Nat.coprime_two_left.mpr ho).pow_left L) hg ok)
  have ht : (2^K)^m < 2^b*(8*2^L) :=
    h.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
  rw [← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add,
      Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at ht
  omega

/-- 取更多完整块以抵消差分次数。二进制容量的指数至少等于分界以下的输入位数。 -/
private theorem many (hg : G = 4*e*M) (hm : 0 < M) (he : 2 ≤ e)
    (h : (G*M)^2 ≤ B*G*(G*M+(e-1)*(2*M)^2)) :
    M < 2*B := by
  have hg' : 0 < G := by rw [hg]; positivity
  have hb : 0 < B := by
    by_contra! hh
    rw [show B=0 by omega,zero_mul,zero_mul] at h
    exact (not_lt_of_ge h) (by positivity)
  have hx : (e-1)*(2*M)^2 < G*M := by
    rw [hg]
    have := Nat.mul_lt_mul_of_pos_right (by omega : e-1 < e) (show 0 < (2*M)^2 by positivity)
    convert this using 1
    ring
  apply Nat.lt_of_mul_lt_mul_left (a := G*(G*M))
  calc
    _ = (G*M)^2 := by ring
    _ ≤ _ := h
    _ < B*G*(G*M+G*M) := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hx _) (by positivity)
    _ = _ := by ring

theorem wide {L b : ℕ} (d : Codec K) (cap : Capacity W m (2^b)) (hm : m ≤ N)
    (hp : p.Prime) (ho : Odd p) (hR : 4*p ≤ (2^K)^N)
    (hl : 1 ≤ L) (fit : 2^(2+L+K*m*2) ≤ p) (ok : Powers W d N p (2^L)) :
    K*m ≤ b := by
  have hg : 4*2^L*(2^K)^m*(2^K)^m ≤ p := by
    rw [mul_assoc _ ((2^K)^m),← sq,← pow_mul,← pow_mul,show (4:ℕ)=2^2 by decide,
      ← pow_add,← pow_add]
    simpa only [Nat.mul_assoc] using fit
  have he : 2 ≤ 2^L := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have h := many rfl (by positivity) he
    (inequality d cap hm hp ho hR he ((Nat.coprime_two_left.mpr ho).pow_left L) hg ok)
  rw [← pow_mul,← pow_succ',Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at h
  omega

open LucasLocal

variable {Q : Type} [Fintype Q] {L H T s : ℕ}

/-- 将整段容量下界与可提前折返的列往返模型对接。 -/
theorem local_bound (a : Policy Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (hm : m ≤ N)
    (hp : p.Prime) (ho : Odd p) (hR : 4*p ≤ (2^K)^N)
    (hl : 1 ≤ L) (fit : ((2^K)^m)^2 ≤ 2*p)
    (ok : Powers (Reach a H T) d N p (2^L)) :
    (K*m-L-2)*distance (bits K) H m ≤ s*T := by
  by_cases hh : H ≤ m
  · have h := transfer d (bound a hs hh T) hm hp ho hR hl fit ok
    have h' : K*m-L-2 ≤ s*(T/distance (bits K) H m) := by omega
    apply (Nat.mul_le_mul_right _ h').trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · simp [distance,show m+1-H=0 by omega]

theorem local_wide (a : Policy Q (bits K)) (d : Codec K)
    (hs : Fintype.card Q + 1 ≤ 2^s) (hm : m ≤ N)
    (hp : p.Prime) (ho : Odd p) (hR : 4*p ≤ (2^K)^N)
    (hl : 1 ≤ L) (fit : 2^(2+L+K*m*2) ≤ p)
    (ok : Powers (Reach a H T) d N p (2^L)) :
    K*m*distance (bits K) H m ≤ s*T := by
  by_cases hh : H ≤ m
  · have h := wide d (bound a hs hh T) hm hp ho hR hl fit ok
    apply (Nat.mul_le_mul_right _ h).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · simp [distance,show m+1-H=0 by omega]

/-- 只用模数长度的下限与蒙哥马利容量。两个切口分别成立，不能相加。 -/
theorem limits_16384 (a : Policy Q (bits 16384)) (d : Codec 16384)
    (hs : Fintype.card Q + 1 ≤ 2^s) (hp : p.Prime) (ho : Odd p)
    (hR : 4*p ≤ (2^16384)^9) (hb : 2^131071 ≤ p)
    (hl : 1 ≤ L) (ok : Powers (Reach a 2 T) d 9 p (2^L)) :
    (65536-L-2)*589848 ≤ s*T ∧ (L ≤ 32765 → 49152*393232 ≤ s*T) := by
  constructor
  · have fit : ((2^16384)^4)^2 ≤ 2*p := by
      rw [← pow_mul,← pow_mul]
      have twice (i j : ℕ) (he : i=j+1) (h : 2^j ≤ p) : 2^i ≤ 2*p := by
        rw [he,pow_succ']
        exact Nat.mul_le_mul_left _ h
      exact twice _ 131071 (by decide) hb
    exact local_bound a d hs (by decide : 4 ≤ 9) hp ho hR hl fit ok
  · intro hu
    have fit : 2^(2+L+16384*3*2) ≤ p := by
      apply le_trans _ hb
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      exact (Nat.add_le_add_right (Nat.add_le_add_left hu 2) (16384*3*2)).trans
        (by decide : 2+32765+16384*3*2 ≤ 131071)
    exact local_wide a d hs (by decide : 3 ≤ 9) hp ho hR hl fit ok

end BitRace.EF.Criterion.LucasDiff

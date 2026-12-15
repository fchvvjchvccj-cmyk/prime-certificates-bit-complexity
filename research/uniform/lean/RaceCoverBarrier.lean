import RaceQuotientCover

/-! 指数覆盖的必要成本。共享图从常数和底数开始。
    同一中间幂可以被任意多次使用，所有两两差的检查甚至可以免费。 -/

namespace BitRace.EF.Criterion.QuotientCover

open Finset Replay

variable {E D : Finset ℕ} {T t c n b F : ℕ}

/-- 每个乘法门给指数做一次加法，允许平方和保留此前的所有节点。 -/
inductive Chain : ℕ → Finset ℕ → Prop where
  | start : Chain 0 {0,1}
  | step {m : ℕ} {A : Finset ℕ} {x y : ℕ} :
      Chain m A → x ∈ A → y ∈ A → Chain (m+1) (insert (x+y) A)

theorem space (h : Chain c E) : E.card ≤ c+2 ∧ ∀ i ∈ E, i ≤ 2^c := by
  induction h with
  | start => simp
  | @step m A x y _ hx hy ih =>
    constructor
    · exact (card_insert_le _ _).trans (by omega)
    · intro i hi
      rw [pow_succ]
      rcases mem_insert.mp hi with rfl | hi
      · have := ih.2 x hx
        have := ih.2 y hy
        omega
      · have := ih.2 i hi
        omega

def DivCover (T : ℕ) (D : Finset ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ T → ∃ i ∈ D, 0 < i ∧ k ∣ i

theorem volume (h : DivCover T D) (ht : 7 ≤ T) (bound : ∀ i ∈ D, i ≤ 2^c) :
    T ≤ c*D.card := by
  let P := D.filter (fun i => 0 < i)
  have hdiv : T.lcmUpto ∣ ∏ i ∈ P, i := by
    apply Finset.lcm_dvd
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    obtain ⟨i,hi,hpos,hki⟩ := h k hk₁ hk₂
    exact hki.trans (dvd_prod_of_mem id (mem_filter.mpr ⟨hi,hpos⟩))
  have hp : 0 < ∏ i ∈ P, i := prod_pos (fun _ h => (mem_filter.mp h).2)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ T.lcmUpto := Chebyshev.two_pow_le_lcmUpto ht
    _ ≤ ∏ i ∈ P, i := Nat.le_of_dvd hp hdiv
    _ ≤ ∏ _i ∈ P, 2^c := prod_le_prod (fun i hi => bound i (mem_filter.mp hi).1)
    _ ≤ _ := by
      rw [prod_const,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

def gaps (E : Finset ℕ) := (E ×ˢ E).image (fun z => z.1-z.2)

theorem gap_bound (h : Chain c E) (hd : DivCover T (gaps E)) (ht : 7 ≤ T) :
    T ≤ c*(c+2)^2 := by
  have hs := space h
  apply (volume (c := c) hd ht ?_).trans
  · apply Nat.mul_le_mul_left
    apply card_image_le.trans
    rw [card_product,sq]
    exact Nat.mul_le_mul hs.1 hs.1
  · intro i hi
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hi
    exact (Nat.sub_le x y).trans (hs.2 x (mem_product.mp hxy).1)

/-- 对实际耗时 t，另需给出这条路径每步至多 R 个门的收费证明。 -/
theorem necessary {R : ℕ} (hb : 65 ≤ b) (ht : 7 ≤ T)
    (h : Chain c E) (hd : DivCover T (gaps E)) (paid : c ≤ R*t)
    (fast : t ≤ CM.U b) : T ≤ (R*b^2+2)^3 := by
  have hu := (CM.U_lt_mul_pred hb).le.trans
    (show b*(b-1) ≤ b^2 by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hc := paid.trans (Nat.mul_le_mul_left _ (fast.trans hu))
  apply (gap_bound h hd ht).trans
  rw [show (R*b^2+2)^3 = (R*b^2+2)*(R*b^2+2)^2 by ring]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem room_lower (hb : 512 ≤ n.size) : (n.size^3+2)^3 < limit n 1 := by
  let s := n.size/32
  have hs : 16 ≤ s := by unfold s; omega
  have hh : n.size+2 ≤ 2^s := by
    have hu := SlimBound s hs
    unfold s at *
    omega
  have hsmall : n.size^3+2 ≤ (2^s)^3 :=
    (show n.size^3+2 ≤ (n.size+2)^3 by nlinarith).trans (Nat.pow_le_pow_left hh _)
  have he : 2^(s*9+2) ≤ n.sqrt := by
    rw [Nat.le_sqrt,← sq,← pow_mul,← Nat.lt_size]
    unfold s
    omega
  rw [limit,Nat.div_one]
  apply (Nat.pow_le_pow_left hsmall 3).trans_lt
  rw [← pow_mul,← pow_mul]
  rw [pow_add] at he
  have : 0 < 2^(s*9) := by positivity
  rw [show s*(3*3) = s*9 by omega]
  omega
where
  SlimBound (s : ℕ) (hs : 16 ≤ s) : 32*(s+1)+2 ≤ 2^s := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s _ ih => rw [pow_succ]; omega

theorem too_slow (hb : 512 ≤ n.size) (h : Chain c E)
    (hd : DivCover (limit n 1) (gaps E)) (paid : c ≤ t) :
    CM.V n.size < t ∧ CM.U n.size < t := by
  have hl : (n.size^2+2)^3 < limit n 1 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by omega : 0 < n.size) (by decide : 2 ≤ 3)) 2) 3).trans_lt (room_lower hb)
  have ht : 7 ≤ limit n 1 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n.size^2+2 by omega) 3
    omega
  have hu : CM.U n.size < t := by
    by_contra! hfast
    have he := necessary (R := 1) (by omega) ht h hd (by simpa) hfast
    rw [one_mul] at he
    omega
  exact ⟨(CM.V_lt_U (by omega)).trans hu,hu⟩

/-- 无需假定表中指数的位宽，所有差可免费检查。 -/
theorem of_band (h : ∀ i ∈ band T, i ∈ E) (h₀ : 0 ∈ E) : DivCover T (gaps E) := by
  intro k hk hT
  obtain ⟨i,hi,hki⟩ := cover T k hk hT
  have := (band_mem.mp hi).1
  exact ⟨i,mem_image.mpr ⟨(i,0),mem_product.mpr ⟨h i hi,h₀⟩,by simp⟩,by omega,hki⟩

/-- 上半段中任一指数的第一条现有双栈链就会越界。
    后继是任意重放树，不必先知道后面的 gcd 和搬运成本。 -/
theorem first_band {K N i : ℕ} (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 512 ≤ n.size) (hK : K ≤ 5*n.size) (hi : i ∈ band (limit n 1))
    (tree : Tree) (z : Bits) :
    CM.V n.size < CM.U n.size ∧
    CM.U n.size < (Sweep.timed (Mont.clock K N (Binary.calls i)) tree).time z := by
  have hl := (band_mem.mp hi).1
  rw [limit,Nat.div_one] at hl
  have hc : 2^(n.size/4+2) ≤ n.sqrt := by
    rw [Nat.le_sqrt,← sq,← pow_mul,← Nat.lt_size]
    omega
  rw [pow_add] at hc
  have hs : n.size/4+1 < i.size := by
    rw [Nat.lt_size,pow_succ]
    omega
  rw [Sweep.timed_time,Mont.clock]
  apply Mont.over_limit (c := Binary.calls i) hk hn hR (by omega) _ (by omega)
  have ho := (Binary.spec n 1 i).2.1
  omega

/-- 直接套用蒙哥马利门费用时，只需固定个数的有效门便超限。 -/
theorem mont_limit {K N : ℕ} (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (h : Chain c E) (hd : DivCover T (gaps E)) (ht : 7 ≤ T)
    (paid : c * Mont.action K N ≤ t) (fast : t ≤ CM.U n.size) :
    T ≤ ((K-1)/20)*((K-1)/20+2)^2 := by
  have hc : 20*c < K := by
    by_contra! he
    exact fast.not_gt (Mont.over_limit hk hn hR hb he paid).2
  apply (gap_bound h hd ht).trans
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- 将必要下界直接送到固定扫描器的最坏拒绝路径。
    允许每条真实指令至多 R 个门，且允许时限有任意固定加性松弛。 -/
theorem missed_deadline {S : Type} (B : WordScan.Backend S) {z : Bits} {R a : ℕ}
    (hb : 512 ≤ n.size) (hr : 2*R ≤ n.size) (ha : a ≤ n.size^2)
    (hz : z.length = WordScan.width n.size)
    (h : Chain c E) (hd : DivCover (limit n 1) (gaps E)) (paid : c ≤ R * B.work n z) :
    ¬ B.Deadline n a ∧ CM.U n.size + a < (B.tree n).cost z ∧
      CM.V n.size + a < (B.tree n).time z + 1 ∧
      (z ++ [false]).length ≤ budget n.size ∧ (B.tree n).accept (z ++ [false]) = false ∧
      CM.V n.size + a < (B.tree n).time (z ++ [false]) + 1 := by
  have hl := room_lower hb
  have ht : 7 ≤ limit n 1 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n.size^3+2 by omega) 3
    omega
  have hno : CM.U n.size + a < B.work n z := by
    by_contra! h₀
    have hu := (CM.U_lt_mul_pred (by omega : 65 ≤ n.size)).le.trans
      (show n.size*(n.size-1) ≤ n.size^2 by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hc : c ≤ n.size^3 := calc
      _ ≤ R * (2*n.size^2) := paid.trans (Nat.mul_le_mul_left _ (by omega))
      _ = (2*R)*n.size^2 := by ring
      _ ≤ n.size*n.size^2 := Nat.mul_le_mul_right _ hr
      _ = n.size^3 := by ring
    apply hl.not_ge
    apply (gap_bound h hd ht).trans
    rw [show (n.size^3+2)^3 = (n.size^3+2)*(n.size^3+2)^2 by ring]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have hu := CM.V_lt_U (by omega : 65 ≤ n.size)
  obtain ⟨hv,hg⟩ := B.clocks n z hz
  obtain ⟨bad,he,hb'⟩ := B.probe n z hz
  exact ⟨fun fast => by have := fast z hz; omega,by omega,by omega,hb',bad,by omega⟩

end BitRace.EF.Criterion.QuotientCover

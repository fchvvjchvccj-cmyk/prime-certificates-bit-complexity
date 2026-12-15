import LucasOrbitRate

/-! 把所有分界和区间的量词放在同一批起点之后。
本文件只要求存在高位解码器，不要求整列读写或前缀往返。 -/
namespace BitRace.EF.Criterion.LucasOrbitCost
open Finset Sweep LucasSweep LucasCut
variable {p b K N m H s q : ℕ}

abbrev Rows (K : ℕ) := List (Column (bits K))

/-- 在指定分界，用旧高位和短消息唯一恢复新高位。 -/
def decoded (m : ℕ) (F : Rows K → Fin (2^q) → Rows K) : RelationAt (bits K) :=
  fun x y => ∃ t, y.drop m = F (x.drop m) t

theorem decoderCap (F : Rows K → Fin (2^q) → Rows K) :
    Capacity (decoded m F) m (2^q) := by
  intro L src dst base low inj works
  choose t ht using works
  have hi : Function.Injective t := by
    intro i j e
    apply inj
    change (dst i).drop m = (dst j).drop m
    rw [ht i,ht j,low,low,e]
  simpa using Fintype.card_le_of_injective t hi

variable [Fact p.Prime] (d : Codec K) (R : ℕ → ZMod p)

/-- 不同物理分界可共用同一数位编号。允许每个分界有独立的高位解码器。 -/
theorem manyCuts (hp : p % 4 = 3) (unit : ∀ a, R a ≠ 0)
    (up : p < 2^b) (hb : 512 ≤ b) (eq : q = b/16)
    (hR : 4*p ≤ (2^K)^N) (I : Finset ℕ) (level : ℕ → ℕ)
    (cuts : ∀ i ∈ I, 3*q ≤ K*level i ∧ K*level i ≤ 4*q ∧ level i ≤ N)
    (F : ℕ → Rows K → Fin (2^q) → Rows K) :
    ∃ S ⊆ Icc 1 (p/2), p/2 ≤ #S + #I*2^(b-q) ∧
      ∀ v ∈ S, ∀ a < b, ∀ g, 0 < g → g ≤ 4*q → ∀ i ∈ I,
        ¬ Cheap d (decoded (level i) (F i)) N p R a g v := by
  classical
  let D := Icc 1 (p/2)
  have one (i : ℕ) (hi : i ∈ I) :
      ∃ E : Finset ℕ, #E ≤ 2^(b-q) ∧ ∀ v ∈ D, v ∉ E →
        ∀ a < b, ∀ g, 0 < g → g ≤ 4*q →
          ¬ Cheap d (decoded (level i) (F i)) N p R a g v := by
    obtain ⟨lo,top,fit⟩ := cuts i hi
    have ha : 2*p ≤ 2^(b+1-3*q)*(2^K)^(level i) := by
      apply (Nat.mul_le_mul_left 2 up.le).trans
      rw [← pow_mul,← pow_add,← pow_succ']
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    obtain ⟨S,sub,size,h⟩ := simultaneous d R hp unit (decoderCap (F i)) fit hR ha b (4*q)
    have ex := exceptional (by omega : 32 ≤ q) (by omega : 16*q ≤ b) (by omega) top 1
    simp only [Nat.div_one,one_mul] at ex
    refine ⟨D \ S,?_,fun v hv hn => h v (by by_contra he;exact hn (mem_sdiff.mpr ⟨hv,he⟩))⟩
    rw [card_sdiff_of_subset sub,show #D = p/2 by simp [D]]
    omega
  choose! E small valid using one
  let bad := I.biUnion E
  have bound : #bad ≤ #I*2^(b-q) := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum small
  refine ⟨D \ bad,sdiff_subset,?_,?_⟩
  · have h := card_le_card (show D ⊆ (D \ bad) ∪ bad by
      intro v hv
      by_cases he : v ∈ bad
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,he⟩))
    simpa [D] using h.trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))
  · intro v hv a ha g hg top i hi
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hv
    exact valid i hi v hd (fun h => hn (mem_biUnion.mpr ⟨i,hi,h⟩)) a ha g hg top

/-- 每个物理分界的消息分为入口状态、旧副栈弹出、外部读数及表示修正。
只有入口次数按指令不重叠求和，外部读数按每个分界另列。 -/
theorem sumBill (I : Finset ℕ) (entries old : ℕ → ℕ) (read extra T : ℕ)
    (time : ∑ i ∈ I, entries i ≤ T)
    (hard : ∀ i ∈ I, q ≤ s*entries i + 2*old i + 2*read + extra) :
    #I*q ≤ s*T + 2*(∑ i ∈ I, old i) + #I*(2*read+extra) := by
  have h := sum_le_sum hard
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h
  rw [mul_add #I (2*read) extra]
  linarith only [h,Nat.mul_le_mul_left s time]

/-- 单段的通信下界。若从短消息可重建高位，那么所有分界合用同一段时间，
不能把这段时间按分界数重复收费。 -/
theorem interval {a g v extra read T : ℕ}
    (I : Finset ℕ) (level : ℕ → ℕ) (F : ℕ → Rows K → Fin (2^q) → Rows K)
    (hard : ∀ i ∈ I, ¬ Cheap d (decoded (level i) (F i)) N p R a g v)
    (entries old : ℕ → ℕ) (time : ∑ i ∈ I, entries i ≤ T)
    (bridge : ∀ i ∈ I, s*entries i + 2*old i + 2*read + extra < q →
      Cheap d (decoded (level i) (F i)) N p R a g v) :
    #I*q ≤ s*T + 2*(∑ i ∈ I, old i) + #I*(2*read+extra) := by
  exact sumBill I entries old read extra T time fun i hi =>
    le_of_not_gt fun h => hard i hi (bridge i hi h)

/-- 每次进入高侧后，若总栈高至多净降 Δ 位，最多弹出 Δ 个旧副栈位。
此处的 paid 是由逐指令重放给出的计数前提。 -/
theorem drift {Δ T read extra : ℕ} (I : Finset ℕ) (entries old : ℕ → ℕ)
    (time : ∑ i ∈ I, entries i ≤ T)
    (paid : ∀ i ∈ I, old i ≤ Δ*entries i)
    (cost : #I*q ≤ s*T + 2*(∑ i ∈ I, old i) + #I*(2*read+extra)) :
    #I*q ≤ (s+2*Δ)*T + #I*(2*read+extra) := by
  have h := sum_le_sum paid
  rw [← mul_sum] at h
  linarith only [cost,h,Nat.mul_le_mul_left Δ time]

end BitRace.EF.Criterion.LucasOrbitCost

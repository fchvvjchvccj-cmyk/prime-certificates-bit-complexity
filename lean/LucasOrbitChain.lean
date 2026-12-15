import LucasOrbitCost

/-! 同时排除所有短而便宜的区间，然后对任意自适应分段计费。 -/
namespace BitRace.EF.Criterion.LucasOrbitCost
open Finset Sweep LucasSweep LucasCut LucasLocal
variable {p K N m B A G L H T s v : ℕ} [Fact p.Prime]
    {W : RelationAt (bits K)} (d : Codec K) (R : ℕ → ZMod p)

def loss (L G B A M : ℕ) := L * (G * (B*A + (2^G-1)*(2*M)^2))

/-- 好起点的量词先于分段。每段均可依赖原始输入及此前全部历史。 -/
theorem simultaneous (hp : p % 4 = 3) (unit : ∀ a, R a ≠ 0)
    (cap : Capacity W m B) (hm : m ≤ N) (hR : 4*p ≤ (2^K)^N)
    (ha : 2*p ≤ A*(2^K)^m) (L G : ℕ) :
    ∃ S ⊆ Icc 1 (p/2), p/2 ≤ #S + loss L G B A ((2^K)^m) ∧
      ∀ v ∈ S, ∀ a < L, ∀ g, 0 < g → g ≤ G → ¬ Cheap d W N p R a g v := by
  classical
  let bad := (range L).biUnion fun a => (Icc 1 G).biUnion fun g => lucky d W N p R a g
  have bound : #bad ≤ loss L G B A ((2^K)^m) := by
    apply card_biUnion_le.trans
    rw [loss,← card_range L,← smul_eq_mul,← sum_const,card_range]
    apply sum_le_sum
    intro a _
    apply card_biUnion_le.trans
    have size : #(Icc 1 G) = G := by simp
    conv_rhs => lhs; rw [← size]
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro g h
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    apply (few d R hp unit cap hm hR ha a g lo).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hi) _)) _
  refine ⟨Icc 1 (p/2) \ bad,sdiff_subset,?_,?_⟩
  · have hh := card_le_card (show Icc 1 (p/2) ⊆ (Icc 1 (p/2) \ bad) ∪ bad by
      intro x hx
      by_cases h : x ∈ bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    simpa using hh.trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))
  · intro v hv a ha' g lo hi he
    obtain ⟨hv',nv⟩ := mem_sdiff.mp hv
    exact nv (mem_biUnion.mpr ⟨a,mem_range.mpr ha',mem_biUnion.mpr
      ⟨g,mem_Icc.mpr ⟨lo,hi⟩,mem_filter.mpr ⟨hv',he⟩⟩⟩)

variable {Q : Type} (P : Policy Q (bits K))

/-- 仅要求每段两端存在标准帧。两段交界甚至可以免费重选冗余代表。
段内可任意选择往返次数、入口控制状态和折返深度。 -/
def Chain (N H v L c T : ℕ) : Prop :=
  ∃ (start : ℕ → ℕ) (cost : ℕ → ℕ),
    start 0 = 0 ∧ start c = L ∧ StrictMonoOn start (Set.Iic c) ∧
    (∑ i ∈ range c, cost i) ≤ T ∧
    ∀ i < c, Cheap d (Reach P H (cost i)) N p R (start i) (start (i+1)-start i) v

/-- 花费不超过 T 的段，高位通信量按实际走过的深度收费。
任意长段总数至多 L/(G+1)，不为这些长段收取任何费用。 -/
theorem chain_bill {c D : ℕ} (pos : 0 < D)
    (hard : ∀ a < L, ∀ g, 0 < g → g ≤ G →
      ¬ Cheap d (Reach P H (D-1)) N p R a g v)
    (run : Chain d R P N H v L c T) :
    (c-L/(G+1))*D ≤ T := by
  classical
  obtain ⟨u,t,h0,hl,hmono,bill,works⟩ := run
  let g := fun i => u (i+1)-u i
  let long := (range c).filter fun i => G < g i
  let short := (range c).filter fun i => ¬ G < g i
  have step (i : ℕ) (h : i < c) : u i < u (i+1) :=
    hmono (show i ≤ c by omega) (show i+1 ≤ c from h) (by omega)
  have sumG : ∑ i ∈ range c, g i = L := by
    have hs (k : ℕ) (hk : k ≤ c) : ∑ i ∈ range k, g i = u k := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        rw [sum_range_succ,ih (by omega)]
        have := step k hk
        unfold g
        omega
    exact (hs _ le_rfl).trans hl
  have card : #long ≤ L/(G+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < G+1)).mpr
    calc
      _ = ∑ _i ∈ long, (G+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ long, g i := sum_le_sum fun i h => (mem_filter.mp h).2
      _ ≤ _ := (sum_le_sum_of_subset (filter_subset _ _)).trans_eq sumG
  have charge (i : ℕ) (hi : i ∈ short) : D ≤ t i := by
    obtain ⟨h,hg⟩ := mem_filter.mp hi
    have h' := mem_range.mp h
    have a := step i h'
    have b : u i < u c := hmono (show i ≤ c by omega) (show c ≤ c from le_rfl) h'
    rw [hl] at b
    by_contra! low
    apply hard _ b (g i) (by unfold g; omega) (by omega)
    obtain ⟨x,y,hx,hy,ex,ey,qs,paid,done⟩ := works i h'
    exact ⟨x,y,hx,hy,ex,ey,qs,by omega,done⟩
  have part : #long + #short = c := by
    simpa [long,short] using card_filter_add_card_filter_not (s := range c) (fun i => G < g i)
  calc
    _ ≤ #short*D := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _i ∈ short, D := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ short, t i := sum_le_sum charge
    _ ≤ _ := (sum_le_sum_of_subset (filter_subset _ _)).trans bill

/-- 同一批起点对任意分段和任意费用证明同时成立。 -/
theorem adaptive [Fintype Q] (hp : p % 4 = 3) (unit : ∀ a, R a ≠ 0)
    (hs : Fintype.card Q + 1 ≤ 2^s) (hm : m ≤ N) (hh : H ≤ m)
    (hR : 4*p ≤ (2^K)^N) (ha : 2*p ≤ A*(2^K)^m) (L G t : ℕ) :
    ∃ S ⊆ Icc 1 (p/2), p/2 ≤ #S + loss L G (2^(s*t)) A ((2^K)^m) ∧
      ∀ v ∈ S, ∀ c T, Chain d R P N H v L c T →
        (c-L/(G+1))*((t+1)*distance (bits K) H m) ≤ T := by
  let D := distance (bits K) H m
  have hd : 0 < D := Nat.mul_pos (by positivity) (by omega)
  have hd' : 0 < (t+1)*D := by positivity
  have div : ((t+1)*D-1)/D = t := by
    rw [Nat.mul_comm, Nat.mul_succ]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm];omega
    · rw [Nat.mul_comm, Nat.succ_mul];omega
  have cap : Capacity (Reach P H ((t+1)*D-1)) m (2^(s*(((t+1)*D-1)/D))) :=
    LucasLocal.bound P hs hh ((t+1)*D-1)
  rw [div] at cap
  obtain ⟨S,sub,card,h⟩ := simultaneous d R hp unit cap hm hR ha L G
  exact ⟨S,sub,card,fun v hv _ _ => chain_bill d R P hd' (h v hv)⟩

end BitRace.EF.Criterion.LucasOrbitCost

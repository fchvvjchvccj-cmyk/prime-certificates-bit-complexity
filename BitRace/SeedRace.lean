import BitRace.Replay.SeedCheck

/-! A second, rectangular certificate. Its existence is unconditional
on primes. The labels and the indices have to be obtained by the
controller, not by consulting the existence proof. -/
namespace BitRace.ShortSeeds.Table
open BitRace.Relations Finset

def wants (n T : ℕ) (index : ℕ → ℕ) := insert (n-1) ((Icc 1 T).image index)
abbrev Node (n T : ℕ) (index : ℕ → ℕ) := Vertex n.size (wants n T index)
abbrev Label (n T : ℕ) (index : ℕ → ℕ) := Node n T index → ℕ
def ptr (n T : ℕ) (index : ℕ → ℕ) := vertex n.size (wants n T index)
def table (n T : ℕ) (index : ℕ → ℕ) := links n.size (wants n T index)

variable {n T : ℕ} {l : ℕ → ℕ} {x : Label n T l}

theorem cost (n T : ℕ) (l : ℕ → ℕ) :
    Fintype.card (Node n T l) ≤ 5 + (T+1)*((n.size+1)*5) ∧
    Fintype.card (Relations.Task n.size (wants n T l)) ≤ 6 + (T+1)*((n.size+1)*5) := by
  have num : (wants n T l).card ≤ T+1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
    simp
  exact ⟨(vertices _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _),
    (link_count _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) _)⟩

def check (n T : ℕ) (l : ℕ → ℕ) (x : Label n T l) : Bool :=
  (((decide (1 < n ∧ n.sqrt^2 ≠ n ∧ n.Coprime (∏ i, x i)) &&
    decide (∀ i, x i < n)) &&
    decide (∀ j, x (table n T l j).a * x (table n T l j).b ≡ x (table n T l j).c [MOD n])) &&
    decide (x (ptr n T l (n-1)) = 1)) &&
    decide ((Finset.Icc 1 T).filter (fun t => 0 < l t ∧ l t < n ∧ x (ptr n T l (l t)) = t) = Finset.Icc 1 T)

theorem sizes (hn : 1 < n) (len : ∀ i ∈ Icc 1 T, l i < n) :
    ∀ t ∈ wants n T l, t < 2^n.size := by
  intro t ht
  apply lt_of_le_of_lt _ (Nat.lt_size_self n)
  rcases mem_insert.mp ht with h|h
  · omega
  · obtain ⟨_,hi,rfl⟩ := mem_image.mp h
    exact (len _ hi).le

theorem pos_mem {t : ℕ} (ht : t ∈ Icc 1 T) :
    l t ∈ pool n.size (wants n T l) :=
  target_mem _ (mem_insert_of_mem (mem_image.mpr ⟨t,ht,rfl⟩))

theorem end_mem (n T : ℕ) (l : ℕ → ℕ) : n-1 ∈ pool n.size (wants n T l) :=
  target_mem _ (mem_insert_self _ _)

theorem correct (yes : check n T l x = true) : 1 < n ∧ n.sqrt^2 ≠ n ∧ Rich n T := by
  simp only [check,Bool.and_eq_true,Finset.filter_eq_self,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨⟨hn,ns,unit⟩,_⟩,rows⟩,last⟩,info⟩ := yes
  have valid : Valid n x (table n T l) :=
    ⟨fun i => ((Nat.coprime_prod_right_iff.mp unit) i (mem_univ _)).symm,rows⟩
  have sz := sizes (l := l) (T := T) hn (fun i hi => (info i hi).2.1)
  let g := lift valid (dvd_refl n) (ptr n T l 1)
  have eval_at (t) (mem : t ∈ pool n.size (wants n T l)) (pos : 0 < t) :
      (g : ZMod n)^t = (x (ptr n T l t) : ZMod n) := by
    have proj := project (reduce valid (dvd_refl n)) (derives sz mem pos)
    rw [← Units.val_pow_eq_pow_val]
    exact (congrArg Units.val proj).trans (ZMod.coe_unitOfCoprime _ _)
  refine ⟨hn,ns,g,?_,?_⟩
  · rw [eval_at _ (end_mem _ _ _) (by omega),last,Nat.cast_one]
  · intro i hi le
    have h := mem_Icc.mpr (show 1 ≤ i ∧ i ≤ T from ⟨hi,le⟩)
    exact ⟨l i,by rw [eval_at _ (pos_mem h) (info _ h).1,(info _ h).2.2]⟩

end BitRace.ShortSeeds.Table


namespace BitRace.ShortSeeds.Table
open BitRace.Relations Finset

variable {n T : ℕ}

theorem index (hn : 1 < n) {g : ZMod n} (eq : g^(n-1) = 1) {x : ZMod n}
    (mem : member g x) : ∃ a : ℕ, 0 < a ∧ a < n ∧ g^a = x := by
  obtain ⟨a,h⟩ := mem
  have lo : 0 < n-1 := by omega
  have le := Nat.mod_lt a lo
  have pow : g^(a%(n-1)) = x := (pow_eq_pow_of_modEq (Nat.mod_modEq a (n-1)) eq).trans h
  by_cases zero : a%(n-1) = 0
  · rw [zero,pow_zero] at pow
    exact ⟨n-1,lo,by omega,eq.trans pow⟩
  · exact ⟨a%(n-1),by omega,by omega,pow⟩

theorem exists_table (hp : n.Prime) (ht : T < n) :
    ∃ l, ∃ x : Label n T l, check n T l x = true := by
  classical
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨g,eq,seed⟩ := rich_of_prime hp ht
  have nz : g ≠ 0 := by
    have hi := hp.one_lt
    intro zero
    rw [zero,zero_pow (by omega : n-1 ≠ 0)] at eq
    exact zero_ne_one eq
  have get (i : ℕ) (h : i ∈ Icc 1 T) :=
    index hp.one_lt eq (seed i (mem_Icc.mp h).1 (mem_Icc.mp h).2)
  choose! l data using get
  have sz := sizes (l := l) (T := T) hp.one_lt (fun i h => (data i h).2.1)
  let x : Label n T l := fun i => (g^i.val).val
  have unit (i) : n.Coprime (x i) := by
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
    unfold x
    rw [ZMod.natCast_zmod_val]
    exact pow_ne_zero _ nz
  have ns : n.sqrt^2 ≠ n := by
    intro sq
    have dv : n.sqrt ∣ n := ⟨n.sqrt,by rw [← pow_two];exact sq.symm⟩
    have := hp.one_lt
    rcases (Nat.dvd_prime hp).mp dv with h|h
    · rw [h] at sq;omega
    · rw [h] at sq;nlinarith
  refine ⟨l,x,?_⟩
  simp only [check,Bool.and_eq_true,Finset.filter_eq_self,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hp.one_lt,ns,Nat.coprime_prod_right_iff.mpr (fun i _ => unit i)⟩,
    fun _ => ZMod.val_lt _⟩,?_⟩,?_⟩,?_⟩
  · intro s
    have h := (indices sz s).2.2
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    simp only [x,table,ZMod.natCast_zmod_val,← pow_add,h]
  · simp only [x,ptr,vertex_val (end_mem n T l),eq,ZMod.val_one]
  · intro t mem
    obtain ⟨pos,lt,pow⟩ := data t mem
    refine ⟨pos,lt,?_⟩
    simp only [x,ptr,vertex_val (pos_mem (n := n) (l := l) mem),pow,
      ZMod.val_natCast_of_lt ((mem_Icc.mp mem).2.trans_lt ht)]

theorem complete (hb : 2048 ≤ n.size) :
    n.Prime ↔ ∃ l, ∃ x : Label n (limit n.size) l, check n (limit n.size) l x = true := by
  refine ⟨fun hp => exists_table hp (seed_size hb).2,?_⟩
  rintro ⟨_,_,yes⟩
  exact (criterion hb).mpr (correct yes).2

end BitRace.ShortSeeds.Table


/-! The two short-seed certificates use the same numerical threshold.
The continuation still starts with the restored marked input only. -/
namespace BitRace.ShortSeeds

open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {K M p n : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

def Found (n : ℕ) : Prop :=
  (∃ l, ∃ x : Table.Label n (limit n.size) l, Table.check n (limit n.size) l x = true) ∨
  (∃ m : ℕ, ∃ x : Option (Fin m) → ℕ, ∃ E : Fin m → Offset.Ratio.Row (Fin m),
    ∃ i v, test n (limit n.size) x E i v = true)

theorem found_iff (hb : 2048 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => Or.inl ((Table.complete hb).mp hp),?_⟩
  rintro (t | ⟨_,_,_,_,_,pass⟩)
  · exact (Table.complete hb).mpr t
  · exact verified hb pass

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (high K n z → Found n → B.yes n z = true)

theorem safe (large : 2048 ≤ M) (ok : Implements B) : B.Safe :=
  fun _ z hit sel yes => (found_iff (large.trans hit.1)).mpr ((ok _ z hit sel).1 yes)

theorem risk (hp : p.Prime) (hb : 131072 ≤ p.size) (big : M ≤ p.size)
    (ok : Implements B) : B.Risk p (2*p.size) := by
  intro D len picked bad
  apply Marked.scaled_rare hp hb _ (scale_ne hp (by omega) K) len
  intro z hz
  by_contra! h
  have hit := high_reaches hp hb big (K := K) (len z hz) h
  exact bad z hz ⟨hit,(ok p z hit (picked z hz)).2 h ((found_iff (by omega : 2048 ≤ p.size)).mp hp)⟩

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen := by
  apply B.frozen large big (safe B (by omega) ok) _ e3
  intro p hp hb
  exact Or.inr ⟨risk B hp (by omega) hb ok,time p hp hb⟩

end BitRace.ShortSeeds

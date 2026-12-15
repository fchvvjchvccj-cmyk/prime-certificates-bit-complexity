import BitRace.ColumnRace

/-! A shared, indexed carrier for a local order F and the global
prime seeds. Only one set of local rows is checked. -/
namespace BitRace.ShortSeeds.Shared
open BitRace.Relations Finset

def seeds (n : ℕ) := EF.Criterion.Smooth.pool (EF.Criterion.Smooth.cutoff n.size)
def goals (n F : ℕ) (l : ℕ → ℕ) :=
  insert (n-1) ((F.primeFactors.image (fun r => (n-1)/r)) ∪ ((seeds n).image l))

abbrev Node (n F : ℕ) (l : ℕ → ℕ) := Vertex n.size (goals n F l)
abbrev Labels (n F : ℕ) (l : ℕ → ℕ) := Node n F l → ℕ
def ptr (n F : ℕ) (l : ℕ → ℕ) := vertex n.size (goals n F l)
def graph (n F : ℕ) (l : ℕ → ℕ) := links n.size (goals n F l)
def read {n F : ℕ} {l : ℕ → ℕ} (x : Labels n F l) (i : ℕ) := x (ptr n F l i)

variable {n F t r : ℕ} {l : ℕ → ℕ} {x : Labels n F l}

def Short (n : ℕ) (l : ℕ → ℕ) := ∀ t ∈ seeds n, 0 < l t ∧ l t < n

theorem count (n F : ℕ) (l : ℕ → ℕ) :
    Fintype.card (Relations.Task n.size (goals n F l)) ≤
      6 + ((F.primeFactors.card + (seeds n).card)+1)*((n.size+1)*5) := by
  have le : (goals n F l).card ≤ (F.primeFactors.card + (seeds n).card)+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _)
  exact (link_count _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

theorem bound (h : Short n l) : ∀ t ∈ goals n F l, t < 2^n.size := by
  intro t ht
  apply lt_of_le_of_lt _ (Nat.lt_size_self n)
  rcases mem_insert.mp ht with e|e
  · omega
  rcases mem_union.mp e with e|e
  · obtain ⟨_,_,rfl⟩ := mem_image.mp e
    exact Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _)
  · obtain ⟨_,mem,rfl⟩ := mem_image.mp e
    exact (h _ mem).2.le

theorem terminal (n F : ℕ) (l : ℕ → ℕ) : n-1 ∈ pool n.size (goals n F l) :=
  target_mem _ (mem_insert_self _ _)

theorem projected (n : ℕ) (l : ℕ → ℕ) (h : r ∈ F.primeFactors) :
    (n-1)/r ∈ pool n.size (goals n F l) :=
  target_mem _ (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩)))

theorem prime_slot (F : ℕ) (l : ℕ → ℕ) (h : t ∈ seeds n) :
    l t ∈ pool n.size (goals n F l) :=
  target_mem _ (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)))

def Rows {n F : ℕ} {l : ℕ → ℕ} (x : Labels n F l) :=
  ∀ j, x (graph n F l j).a*x (graph n F l j).b ≡ x (graph n F l j).c [MOD n]

theorem split (rows : Rows x) (mem : t ∈ pool n.size (goals n F l)) (ht : 3 ≤ t) :
    (read x (left t) : ZMod n)*read x (right t) = read x t := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact rows (some ⟨t,mem_filter.mpr ⟨mem,ht⟩⟩)

theorem two (rows : Rows x) (unit : n.Coprime (read x 3)) :
    (read x 1 : ZMod n)^2 = read x 2 := by
  have a : (read x 1 : ZMod n)*read x 3 = read x 4 :=
    split rows (small_mem _ _ (t := 4) (by decide) (by decide)) (by decide)
  have b : (read x 1 : ZMod n)*read x 4 = read x 5 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    exact rows none
  have c : (read x 2 : ZMod n)*read x 3 = read x 5 :=
    split rows (small_mem _ _ (t := 5) (by decide) (by decide)) (by decide)
  apply ((ZMod.isUnit_iff_coprime _ _).mpr unit.symm).mul_right_cancel
  rw [sq,mul_assoc,a,b,c]

theorem decode (h : Short n l) (rows : Rows x) (unit : n.Coprime (read x 3))
    (mem : t ∈ pool n.size (goals n F l)) (pos : 0 < t) :
    (read x 1 : ZMod n)^t = read x t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases small : t < 3
    · interval_cases t
      · exact pow_one _
      · exact two rows unit
    have hi := le_of_not_gt small
    obtain ⟨a,b,c,d⟩ := parts hi
    obtain ⟨r,s⟩ := closed (bound h) mem hi
    have eq := split rows mem hi
    rwa [← ih (left t) (b.trans c) r a,← ih (right t) c s (a.trans b),← pow_add,d] at eq

end BitRace.ShortSeeds.Shared

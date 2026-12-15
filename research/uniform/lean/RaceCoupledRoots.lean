import RaceRadixAudit

/-! 非常值有理函数的纤维界，以及带任意布尔查询的形式一般路径。 -/
namespace BitRace.Coupled
open Polynomial
variable {K : Type} [Field K] {D G V : ℕ} {s : Finset K}

theorem zeros (f : K[X]) (nz : f ≠ 0) (h : ∀ x ∈ s, f.eval x = 0) :
    s.card ≤ f.natDegree := by
  classical
  have sub : s ⊆ f.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (h x hx))
  exact (Finset.card_le_card sub).trans (f.roots.toFinset_card_le.trans (card_roots' _))

theorem rational (a b f : K[X]) (nf : f ≠ 0)
    (nc : ∀ y : K, a - C y * b ≠ 0) (da : a.natDegree ≤ G) (db : b.natDegree ≤ G)
    (hit : ∀ x ∈ s, ∃ y, f.eval y = 0 ∧ a.eval x = y*b.eval x) :
    s.card ≤ G*f.natDegree := by
  classical
  let t := f.roots.toFinset
  let u := fun y : K => s.filter fun x => (a - C y*b).eval x = 0
  have sub : s ⊆ t.biUnion u := by
    intro x hx
    obtain ⟨y,hy,e⟩ := hit x hx
    exact Finset.mem_biUnion.mpr ⟨y,Multiset.mem_toFinset.mpr ((mem_roots nf).mpr hy),
      Finset.mem_filter.mpr ⟨hx,by simp [e]⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ y ∈ t, (u y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ t, G := Finset.sum_le_sum fun y _ =>
      (zeros _ (nc y) (fun _ hx => (Finset.mem_filter.mp hx).2)).trans
        ((natDegree_sub_le ..).trans (max_le da ((natDegree_C_mul_le ..).trans db)))
    _ = G*t.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (f.roots.toFinset_card_le.trans (card_roots' _))

/-- t 是余下的判零次数，r 是余下任意布尔查询次数。
    首次偏离时不对特殊分支的后续行为加任何限制。 -/
inductive Spine (K : Type) [Field K] (D : ℕ) : ℕ → ℕ → Finset K → Prop
  | stop {t r s} (small : s.card ≤ D) : Spine K D t r s
  | test {t r s a} (f : K[X]) (nf : f ≠ 0) (deg : f.natDegree ≤ D)
      (escape : ∀ x ∈ s, x ∉ a → f.eval x = 0)
      (next : Spine K D t r a) : Spine K D (t+1) r s
  | bit {t r s a b} (split : ∀ x ∈ s, x ∈ a ∨ x ∈ b)
      (left : Spine K D t r a) (right : Spine K D t r b) : Spine K D t (r+1) s

theorem count {t r : ℕ} (path : Spine K D t r s) :
    s.card ≤ 2^r * ((t+1)*D) := by
  classical
  induction path with
  | @stop t r s small =>
    exact small.trans ((Nat.le_mul_of_pos_left D (Nat.succ_pos t)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  | @test t r s a f nf deg escape _ ih =>
    have h : (s \ a).card ≤ D := (zeros f nf (fun x hx =>
      (Finset.mem_sdiff.mp hx).elim (escape x))).trans deg
    have sub : s ⊆ a ∪ (s \ a) := by intro x hx;simp [hx]
    have z := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [Nat.succ_mul,mul_add (2^r)]
    exact z.trans (Nat.add_le_add ih (h.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  | @bit t r s a b split _ _ left right =>
    have sub : s ⊆ a ∪ b := fun x hx => Finset.mem_union.mpr (split x hx)
    rw [pow_succ,mul_two,add_mul]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add left right))

end BitRace.Coupled

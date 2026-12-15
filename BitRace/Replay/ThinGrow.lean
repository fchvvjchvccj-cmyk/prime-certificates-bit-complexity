import BitRace.Replay.ThinExtend

/-! Charge each new vertex at most one new path edge. No unused
edge may have both ends in a small ball. -/
namespace BitRace.ShortSeeds.Atoms.Thin.Ends
open Finset
variable {I : Type} [DecidableEq I] {S A : Finset ℕ} {x : I → ℕ}
    {V W : Finset I} {r : I} {H n t : ℕ} (e : Ends I)

theorem grow (h : Suitable S H) (pos : 0 < H) (sub : A ⊆ S)
    (thick : e.Thick A V) (link : e.Linked x n S) (unit : (x r).Coprime n) (inside : r ∈ V)
    (room : H^(2*t+1) < n) :
    ∃ W ⊆ V, ∃ U : Finset ℕ, U.card ≤ W.card ∧ 2^t ≤ W.card ∧
      ∀ v ∈ W, Rep n H S U x r v t := by
  classical
  induction t with
  | zero =>
    refine ⟨{r},singleton_subset_iff.mpr inside,∅,by simp,by simp,?_⟩
    intro w hw
    rw [mem_singleton.mp hw]
    exact root _ _ _ _ _
  | succ t ih =>
    have before := lt_of_le_of_lt (Nat.pow_le_pow_right pos
      (show 2*t+1 ≤ 2*(t+1)+1 by omega)) room
    obtain ⟨W,win,U,card,many,reps⟩ := ih before
    let Z := W ∪ e.adj A W
    have zsub : Z ⊆ V := by
      intro v hv
      rcases mem_union.mp hv with old|fresh
      · exact win old
      rcases mem_union.mp fresh with left|right
      · obtain ⟨a,m,rfl⟩ := mem_image.mp left
        exact (thick.2.1 _ (mem_filter.mp m).1).1
      · obtain ⟨a,m,rfl⟩ := mem_image.mp right
        exact (thick.2.1 _ (mem_filter.mp m).1).2
    have select (v) (hv : v ∈ Z \ W) : ∃ a ∈ A,
        (e.L a = v ∧ e.R a ∈ W) ∨ (e.R a = v ∧ e.L a ∈ W) := by
      obtain ⟨vz,no⟩ := mem_sdiff.mp hv
      exact e.reaches _ (mem_sdiff.mpr ⟨(mem_union.mp vz).resolve_left no,no⟩)
    choose! take ht using select
    let Y := U ∪ (Z \ W).image take
    have inc : W ⊆ Z := subset_union_left
    have bound : Y.card ≤ Z.card := by
      refine (card_union_le _ _).trans ((Nat.add_le_add card card_image_le).trans ?_)
      rw [add_comm,card_sdiff_add_card_eq_card inc]
    have more (v) (mem : v ∈ Z) : Rep n H S Y x r v (t+1) := by
      by_cases old : v ∈ W
      · exact lengthen (reps v old) pos subset_union_left
      have new := mem_sdiff.mpr ⟨mem,old⟩
      obtain ⟨ha,orient⟩ := ht v new
      have alive := sub ha
      have used : take v ∈ Y := mem_union_right _ (mem_image.mpr ⟨v,new,rfl⟩)
      have same := link _ alive
      rcases orient with ⟨eq,lo⟩|⟨eq,lo⟩
      · exact move h alive subset_union_left used (reps _ lo) (Or.inr (by rwa [eq] at same))
      · exact move h alive subset_union_left used (reps _ lo) (Or.inl (by rwa [eq] at same))
    have old : (e.inner A W).card ≤ W.card :=
      (card_le_card (e.no_extra h pos before sub link unit reps)).trans card
    have add := e.edges (S := A) (V := W) (fun v hv => thick.2.2 v (win hv))
    have fit : e.touch A W ⊆ e.inner A Z := by
      intro a ha
      refine mem_filter.mpr ⟨(mem_filter.mp ha).1,?_,?_⟩
      · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩))
    have count := (card_le_card fit).trans (card_le_card (e.no_extra h pos room sub link unit more))
    refine ⟨Z,zsub,Y,bound,?_,more⟩
    rw [pow_succ]
    omega

theorem sparse (h : Suitable S H) (pos : 0 < H) (link : e.Linked x n S)
    (units : ∀ i ∈ V, (x i).Coprime n) (inside : e.Inside S V)
    (room : H^(2*t+1) < n) (fit : V.card < 2^t) : S.card ≤ 2*V.card := by
  by_contra! large
  obtain ⟨A,sub,W,win,thick⟩ := e.prune inside large
  obtain ⟨r,hr⟩ := thick.1
  obtain ⟨Z,z,_,_,count,_⟩ := e.grow h pos sub thick link (units _ (win hr)) hr room
  exact fit.not_ge (count.trans (card_le_card (z.trans win)))

end BitRace.ShortSeeds.Atoms.Thin.Ends

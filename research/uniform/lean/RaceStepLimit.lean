import RaceStepMass

/-! 与冻结预算比较。所有结论仅针对具有 Stored 所述检查点的实现。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

theorem exceeds {b : ℕ} (hb : 1024≤b) : 32*CM.U b < 31*rounds b^2 := by
  have h := Nat.pow_le_pow_left (margin hb).2 2
  have h' := Nat.mul_le_mul_right b hb
  nlinarith only [CM.U_upper b,h,h',hb]

variable {p : ℕ} {S : Type} {P : Plan S} {l : Layout p} {s : Schedule p}

theorem fail (hp : p.Prime) (hb : 1024≤p.size) (hw : Fold.pick p=p.size-1)
    (spec : Fold.Uniform p (P.tree p)) (H : Stored P p l s) :
    (∃ z ∈ (P.tree p).good, CM.V p.size < (P.tree p).time z + 1) ∧
    ¬(P.tree p).Pays p.size := by
  let : Fact p.Prime := ⟨hp⟩
  let t := P.tree p
  let A := t.good \ rare t l s
  have hd : 31*t.good.card ≤ 32*A.card := most hb hw spec l s
  obtain ⟨z,hz,_⟩ := spec.reach hp
  have hg : 0<t.good.card := card_pos.mpr ⟨z,hz⟩
  have ho := exceeds hb
  have hs (w : Bits) (ha : w ∈ A) : rounds p.size^2 ≤ t.time w :=
    path_bound H (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
  constructor
  · obtain ⟨w,ha⟩ := card_pos.mp (show 0<A.card by omega)
    have := CM.V_le_U p.size
    have hh := hs w ha
    exact ⟨w,(mem_sdiff.mp ha).1,show CM.V p.size<t.time w+1 by omega⟩
  rw [spec.cancel,not_lt]
  have he : CM.U p.size*t.good.card ≤ A.card*rounds p.size^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_right ho hg
    have h₂ := Nat.mul_le_mul_right (rounds p.size^2) hd
    nlinarith only [h₁,h₂]
  apply he.trans
  calc
    _ = ∑ _ ∈ A, rounds p.size^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ w ∈ A, t.cost w := sum_le_sum fun w hw => (hs w hw).trans (Nat.le_add_right _ _)
    _ ≤ _ := sum_le_sum_of_subset ((sdiff_subset).trans (filter_subset _ _))

theorem barrier (P : Plan S) (spec : ∀ n, Fold.Uniform n (P.tree n))
    (store : ∀ n : ℕ, n.Prime → 1024≤n.size → Solo.select n=none →
      ∃ l s, Nonempty (Stored P n l s)) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ Solo.select p=none ∧
      (∃ z ∈ (P.tree p).good, CM.V p.size < (P.tree p).time z+1) ∧
      ¬(P.tree p).Pays p.size := by
  obtain ⟨p,hl,hp,hb,he,hw⟩ := family L
  obtain ⟨l,s,⟨H⟩⟩ := store p hp hb he
  exact ⟨p,hl,hp,he,fail hp hb hw (spec p) H⟩

end BitRace.PlusTrace.Step

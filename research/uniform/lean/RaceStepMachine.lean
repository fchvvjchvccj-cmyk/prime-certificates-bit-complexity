import RaceStepSkip

/-! 即使所有非算术指令都尽量早退，满足端点条件的验证器在预算处仍未停机。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

variable {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start)=0)

include entry in
theorem compiled (spec : ∀ n, Fold.Uniform n (P.tree n))
    (store : ∀ n : ℕ, ∀ hp : n.Prime, 1024≤n.size → Solo.select n=none →
      ∃ (u v : ℕ) (h : Solo.Split n u v) (c : ℕ → ZMod n) (hc : ∀ i, c i ≠ 0)
        (l : Layout n), Nonempty (Stored P n l (binary hp h c hc))) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ Solo.select p=none ∧
      ¬(P.tree p).Pays p.size ∧
      ∃ A ⊆ (P.tree p).good, A.Nonempty ∧ 31*(P.tree p).good.card ≤ 32*A.card ∧
        ∀ z ∈ A, run k (compile e P.K false) false p z (CM.V p.size) = none ∧
          run k (compile e P.K true) true p z (CM.U p.size) = none := by
  obtain ⟨p,hl,hp,hb,he,hw⟩ := family L
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,h,c,hc,l,⟨H⟩⟩ := store p hp hb he
  have hm := most hb hw (spec p) l (binary hp h c hc)
  obtain ⟨w,hw',_⟩ := (spec p).reach hp
  have hg := card_pos.mpr (show (P.tree p).good.Nonempty from ⟨w,hw'⟩)
  refine ⟨p,hl,hp,he,(fail hp hb hw (spec p) H).2,_,sdiff_subset,?_,hm,?_⟩
  · apply card_pos.mp;omega
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
  have ht := path_bound H h₁ h₂
  have hu := exceeds hb
  have hv := CM.V_le_U p.size
  rw [P.ver_fuel e entry,P.gen_fuel e entry p (mem_filter.mp h₁).1]
  unfold Tree.cost
  constructor <;> exact ite_eq_right (by omega)

end BitRace.PlusTrace.Step

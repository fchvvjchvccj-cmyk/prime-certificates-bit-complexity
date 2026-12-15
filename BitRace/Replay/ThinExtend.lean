import BitRace.Replay.ThinEdges

namespace BitRace.ShortSeeds.Atoms.Thin
open Finset
variable {I : Type} {S U Y : Finset ℕ} {x : I → ℕ} {H n t a : ℕ} {r v w : I}

theorem lengthen (rep : Rep n H S U x r v t) (pos : 0 < H) (sub : U ⊆ Y) :
    Rep n H S Y x r v (t+1) := by
  obtain ⟨a,b,ap,bp,al,bl,e,u⟩ := rep
  have d := Nat.pow_le_pow_right pos (Nat.le_succ t)
  exact ⟨a,b,ap,bp,al.trans d,bl.trans d,e,fun i hi no => u i hi (mt (@sub i) no)⟩

theorem factors (h : Suitable S H) (ha : a ∈ S) (hy : a ∈ Y)
    {i : ℕ} (hi : i ∈ S) (no : i ∉ Y) : i.Coprime a := by
  have base : a ∈ S.erase i := mem_erase.mpr ⟨fun eq => no (eq ▸ hy),ha⟩
  exact (h.2 i hi).of_dvd_right (dvd_prod_of_mem (fun m => m) base)

theorem move (h : Suitable S H) (ha : a ∈ S) (sub : U ⊆ Y) (hy : a ∈ Y)
    (rep : Rep n H S U x r v t) (edge : x v ≡ a*x w [MOD n] ∨ x w ≡ a*x v [MOD n]) :
    Rep n H S Y x r w (t+1) := by
  obtain ⟨b,c,bp,cp,bl,cl,e,u⟩ := rep
  have ap : 0 < a := lt_trans (by decide) (h.1 _ ha).1
  have al := (h.1 _ ha).2
  have pos := ap.trans_le al
  have step := Nat.pow_le_pow_right pos (Nat.le_succ t)
  rcases edge with link|link
  · refine ⟨b*a,c,Nat.mul_pos bp ap,cp,?_,cl.trans step,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul bl al
    · calc
        _ = (a*x w)*b := by ring
        _ ≡ x v*b [MOD n] := link.symm.mul_right b
        _ ≡ _ [MOD n] := e
    · intro i hi no
      obtain ⟨p,q⟩ := u i hi (mt (@sub i) no)
      exact ⟨p.mul_right (factors h ha hy hi no),q⟩
  · refine ⟨b,c*a,bp,Nat.mul_pos cp ap,bl.trans step,?_,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul cl al
    · calc
        _ ≡ a*x v*b [MOD n] := link.mul_right b
        _ = x v*b*a := by ring
        _ ≡ x r*c*a [MOD n] := e.mul_right a
        _ = _ := mul_assoc _ _ _
    · intro i hi no
      obtain ⟨p,q⟩ := u i hi (mt (@sub i) no)
      exact ⟨p,q.mul_right (factors h ha hy hi no)⟩

namespace Ends
variable [DecidableEq I] {V W : Finset I} {A : Finset ℕ} (e : Ends I)

def Linked (x : I → ℕ) (n : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, x (e.L a) ≡ a*x (e.R a) [MOD n]

theorem no_extra (h : Suitable S H) (pos : 0 < H) (room : H^(2*t+1) < n)
    (sub : A ⊆ S) (link : e.Linked x n S) (unit : (x r).Coprime n)
    (rep : ∀ v ∈ W, Rep n H S U x r v t) :
    e.inner A W ⊆ U := by
  intro a mem
  obtain ⟨ha,l,k⟩ := mem_filter.mp mem
  by_contra no
  exact fresh h (sub ha) no pos room unit (rep _ l) (rep _ k) (link _ (sub ha))

def adj (A : Finset ℕ) (W : Finset I) :=
  (e.touch A W).image e.L ∪ (e.touch A W).image e.R

theorem reaches (v : I) (hv : v ∈ e.adj A W \ W) :
    ∃ a ∈ A, (e.L a = v ∧ e.R a ∈ W) ∨ (e.R a = v ∧ e.L a ∈ W) := by
  obtain ⟨mem,no⟩ := mem_sdiff.mp hv
  rcases mem_union.mp mem with t|t
  · obtain ⟨a,h,rfl⟩ := mem_image.mp t
    obtain ⟨ha,h⟩ := mem_filter.mp h
    exact ⟨a,ha,Or.inl ⟨rfl,h.resolve_left no⟩⟩
  · obtain ⟨a,h,rfl⟩ := mem_image.mp t
    obtain ⟨ha,h⟩ := mem_filter.mp h
    exact ⟨a,ha,Or.inr ⟨rfl,h.resolve_right no⟩⟩

end Ends
end BitRace.ShortSeeds.Atoms.Thin

import BitRace.Replay.GramBorder

namespace BitRace.Relations.Volume
open Matrix Finset
variable {I : Type} [DecidableEq I] {G : Matrix I I ℝ} {s : Finset I} {a : I}

def part (G : Matrix I I ℝ) (s : Finset I) := G.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)
def vol (G : Matrix I I ℝ) (s : Finset I) := (part G s).det

theorem inc (ha : a ∉ s) :
    ∃ e : (↥s ⊕ Unit) ≃ ↥(insert a s),
      (∀ i : ↥s, (e (.inl i)).val = i.val) ∧ (e (.inr ())).val = a := by
  let f : (↥s ⊕ Unit) → ↥(insert a s)
    | .inl i => ⟨i.val,mem_insert_of_mem i.property⟩
    | .inr _ => ⟨a,mem_insert_self _ _⟩
  have inj : Function.Injective f := by
    rintro (x|⟨⟩) (y|⟨⟩) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : ↥(insert a s) => t.val) h))
    · have eq : x.val = a := congrArg Subtype.val h
      exact (ha (eq ▸ x.property)).elim
    · have eq : y.val = a := (congrArg Subtype.val h).symm
      exact (ha (eq ▸ y.property)).elim
    · rfl
  have eq : Fintype.card (↥s ⊕ Unit) = Fintype.card ↥(insert a s) := by simp [ha]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩),
    fun i => rfl,rfl⟩

theorem insert_bound (hp : G.PosDef) (diag : ∀ i, G i i = 3) (ha : a ∉ s) :
    vol G (insert a s) ≤ vol G s * 3 ∧
    ((∃ i ∈ s, 1 ≤ (G i a)^2) → vol G (insert a s) ≤ vol G s * (8/3)) := by
  obtain ⟨e,hl,hr⟩ := inc ha
  let v (i : ↥s) := G i.val a
  have eq : (part G (insert a s)).submatrix e e =
      fromBlocks (part G s) (Matrix.of fun i (_ : Unit) => v i)
        (Matrix.of fun (_ : Unit) j => v j) (Matrix.of fun (_ _ : Unit) => (3:ℝ)) := by
    ext (i|⟨⟩) (j|⟨⟩)
    · simp [part,hl]
    · simp [part,hl,hr,v]
    · simp [part,hl,hr,v,hp.isHermitian.isSymm.apply a j.val]
    · simp [part,hr,diag]
  have h := border (A := part G s) (hp.submatrix Subtype.val_injective)
    (fun i => diag i.val) v
  dsimp only at h
  rw [← eq,det_submatrix_equiv_self] at h
  exact ⟨h.1,fun ⟨i,mem,edge⟩ => h.2 ⟨⟨i,mem⟩,edge⟩⟩

theorem positive (hp : G.PosDef) (s : Finset I) : 0 < vol G s :=
  (show (part G s).PosDef from hp.submatrix Subtype.val_injective).det_pos

theorem initial (G : Matrix I I ℝ) : vol G ∅ = 1 := by
  rw [vol]
  exact det_isEmpty

theorem terminal [Fintype I] (G : Matrix I I ℝ) : vol G univ = G.det := by
  let e : ↥(univ : Finset I) ≃ I := ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,
    fun _ => rfl,fun _ => rfl⟩
  exact det_submatrix_equiv_self e G

end BitRace.Relations.Volume

import LatticeLoss

/-! 任意预定长度的自适应仿射段，展开后只比较段首的有限份仿射式。 -/
namespace BitRace.LatticeEnd

abbrev Reg (r : ℕ) := Fin r → ℤ

variable {r : ℕ} {Q T : Type} [Fintype T]

structure LinearCode (Q T : Type) (r : ℕ) where
  ask : Q → T → (Reg r →ᵃ[ℤ] ℤ)
  go : Q → (T → Bool) → Q
  change : Q → (T → Bool) → (Reg r →ᵃ[ℤ] Reg r)

def readSigns {I : Type} (f : I → (Reg r →ᵃ[ℤ] ℤ)) (x : Reg r) : I → Bool :=
  fun i => decide (f i x < 0)

def basic (P : LinearCode Q T r) (p : Q × Reg r) : Q × Reg r :=
  let v := readSigns (P.ask p.1) p.2
  (P.go p.1 v,P.change p.1 v p.2)

theorem unfoldPath (P : LinearCode Q T r) (K : ℕ) (q : Q) :
    ∃ (I : Type) (_ : Fintype I) (ask : I → (Reg r →ᵃ[ℤ] ℤ))
      (go : (I → Bool) → Q) (out : (I → Bool) → (Reg r →ᵃ[ℤ] Reg r)),
    ∀ x, (basic P)^[K] (q,x) =
      (go (readSigns ask x),out (readSigns ask x) x) := by
  classical
  induction K generalizing q with
  | zero =>
    exact ⟨Empty,inferInstance,Empty.elim,fun _ => q,fun _ => AffineMap.id ℤ _,fun _ => rfl⟩
  | succ K ih =>
    choose I fi tests states maps h using ih
    let : ∀ p, Fintype (I p) := fi
    let B := T → Bool
    let L := T ⊕ (Σ v : B, I (P.go q v))
    let a : L → (Reg r →ᵃ[ℤ] ℤ) := Sum.elim (P.ask q)
      (fun z => (tests (P.go q z.1) z.2).comp (P.change q z.1))
    let first (g : L → Bool) := fun t => g (.inl t)
    let rest (g : L → Bool) := fun i : I (P.go q (first g)) => g (.inr ⟨first g,i⟩)
    refine ⟨L,inferInstance,a,fun g => states (P.go q (first g)) (rest g),
      fun g => (maps (P.go q (first g)) (rest g)).comp (P.change q (first g)),?_⟩
    intro x
    rw [Function.iterate_succ_apply]
    exact h (P.go q (readSigns (P.ask q) x)) (P.change q (readSigns (P.ask q) x) x)

end BitRace.LatticeEnd

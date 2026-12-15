import RaceJacCap

/-! 加权六边形的整数分箱证明。三个正方形重排成半径为 h 的离散六边形。 -/
namespace BitRace.Jac
abbrev Tile (h : ℕ) := Fin (3*h) × Fin h

def tile {h : ℕ} (z : Tile h) : ℕ × ℕ :=
  let x := z.1.val
  let y := z.2.val
  if x<h then (x,y+h)
  else if x<2*h then (x,y)
  else if x+y<3*h then (x-h,y+h)
  else (x-2*h,y)

def inside (h : ℕ) (z : ℕ × ℕ) :=
  z.1<2*h ∧ z.2<2*h ∧ h≤z.1+z.2 ∧ z.1+z.2<3*h

theorem cover {h : ℕ} (z : Tile h) : inside h (tile z) := by
  have a := z.1.isLt
  have b := z.2.isLt
  unfold inside tile
  dsimp
  split_ifs <;> simp only <;> omega

theorem unique {h : ℕ} : Function.Injective (tile (h:=h)) := by
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩ eq
  simp only [tile] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;>
    simp only [Prod.mk.injEq,Fin.mk.injEq] <;> omega

theorem packing {h A B d : ℕ} (pa : 0<A) (pb : 0<B)
    (large : A*B*d < 3*h*h) (direction : ℕ × ℕ → Fin d) :
    ∃ x y : ℕ × ℕ, x≠y ∧ inside h x ∧ inside h y ∧
      x.1%A=y.1%A ∧ x.2%B=y.2%B ∧ direction x=direction y ∧
      window (2*h) ((x.1:ℤ)-y.1) ∧ window (2*h) ((x.2:ℤ)-y.2) ∧
      window (2*h) (((x.1:ℤ)-y.1)+((x.2:ℤ)-y.2)) := by
  let code (x : ℕ × ℕ) : (Fin A × Fin B) × Fin d :=
    ((⟨x.1%A,Nat.mod_lt _ pa⟩,⟨x.2%B,Nat.mod_lt _ pb⟩),direction x)
  obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Tile h => code (tile t)) (by simpa only [Tile,Fintype.card_prod,Fintype.card_fin])
  have e := cover u
  have f := cover v
  simp only [code,Prod.mk.injEq,Fin.mk.injEq] at same
  refine ⟨tile u,tile v,fun eq => ne (unique eq),e,f,same.1.1,same.1.2,same.2,?_⟩
  unfold inside at e f
  unfold window
  omega

#print axioms unique
#print axioms packing
end BitRace.Jac

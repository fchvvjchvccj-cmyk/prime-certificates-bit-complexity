import BitRace.Replay.LocalSimple
import BitRace.Replay.LocalSpread

/-! Existence of a local relation with only two signed coefficients.
Both fit into roughly half of the input width. -/
namespace BitRace.LocalNorm
open Polynomial Finset
variable {p h H : ℕ} {a b : ℤ}

noncomputable def affine (a b : ℤ) : ℤ[X] := C a * X + C b

theorem affine_value [Fact p.Prime] (r : ZMod p) (a b : ℤ) :
    (reduce (ZMod p) (affine a b)).eval r = (a:ZMod p)*r + b := by
  simp [affine,reduce]

theorem lattice [Fact p.Prime] (r : ZMod p) (wide : p < H^2) (small : H ≤ p) :
    ∃ a b : ℤ, a.natAbs < H ∧ b.natAbs < H ∧
      (a:ZMod p) ≠ 0 ∧ (a:ZMod p)*r + b = 0 := by
  let tag (u : Fin H × Fin H) := (u.1.val:ZMod p)*r+u.2.val
  have count : Fintype.card (ZMod p) < Fintype.card (Fin H × Fin H) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,← pow_two]
    exact wide
  obtain ⟨⟨i,j⟩,⟨u,v⟩,ne,share⟩ := Fintype.exists_ne_map_eq_of_card_lt tag count
  change (i.val:ZMod p)*r+j.val = (u.val:ZMod p)*r+v.val at share
  have same (x y : Fin H) (e : (x.val:ZMod p) = y.val) : x=y :=
    Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt
      (x.isLt.trans_le small) (y.isLt.trans_le small))
  refine ⟨(i.val:ℤ)-u.val,(j.val:ℤ)-v.val,by omega,by omega,?_,?_⟩
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Ne,sub_eq_zero]
    intro equal
    rw [equal,add_right_inj] at share
    exact ne (Prod.ext (same i u equal) (same j v share))
  · push_cast
    linear_combination share

theorem right_pair (hp : p.Prime) [Fact p.Prime] (positive : 0 < h)
    (div : h ∣ p-1) {r : ZMod p} (root : IsPrimitiveRoot r h)
    (na : (a:ZMod p) ≠ 0) (zero : (a:ZMod p)*r + b = 0) :
    Pass p h (affine a b) := by
  have mem := (mem_primitiveRoots positive).mpr root
  let g (x : ZMod p) := (reduce (ZMod p) (affine a b)).eval x
  have one : g r = 0 := (affine_value _ _ _).trans zero
  have uniq (y) (_ : y ∈ primitiveRoots h (ZMod p)) (e : g y = 0) : y = r := by
    have t := (affine_value y a b).symm.trans e
    exact mul_left_cancel₀ na (add_right_cancel (t.trans zero.symm))
  have pair := (alone (primitiveRoots h (ZMod p)) g).mpr ⟨r,mem,one,uniq⟩
  have eq : reduce (ZMod p) (equation h (affine a b)) = values (primitiveRoots h (ZMod p)) g :=
    spread _ root
  rw [← eq,reduce,coeff_map,coeff_map] at pair
  have no : p.Coprime h := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt positive ((Nat.le_of_dvd
      (by have := hp.one_lt;omega : 0 < p-1) div).trans_lt (by have := hp.one_lt;omega)))
  refine ⟨positive,no.symm,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pair.1,
    hp.coprime_iff_not_dvd.mpr ?_⟩
  rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact pair.2

theorem affine_exists (hp : p.Prime) (positive : 0 < h) (div : h ∣ p-1) :
    ∃ a b : ℤ, a.natAbs ≤ p.sqrt ∧ b.natAbs ≤ p.sqrt ∧ Pass p h (affine a b) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let y := g^((p-1)/h)
  have ord : orderOf (y:ZMod p) = h := by
    rw [orderOf_units]
    have d : h ∣ orderOf g := by rwa [hg]
    unfold y
    rw [← hg,orderOf_pow_orderOf_div (orderOf_pos g).ne' d]
  have pr : IsPrimitiveRoot (y:ZMod p) h := ord ▸ IsPrimitiveRoot.orderOf (y:ZMod p)
  have size : p.sqrt+1 ≤ p := Nat.sqrt_lt_self hp.one_lt
  obtain ⟨a,b,e,f,u,hz⟩ := lattice (y:ZMod p) (by rw [pow_two];exact Nat.lt_succ_sqrt p) size
  exact ⟨a,b,by omega,by omega,right_pair hp positive div pr u hz⟩

end BitRace.LocalNorm

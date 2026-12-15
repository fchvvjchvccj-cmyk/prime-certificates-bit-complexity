import BitRace.Replay.LocalFit

/-! Every allowed local order on a prime has a low-height witness.
The short-coefficient bounds hold for composite orders too. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset
variable {p h : ℕ}

def block (p h : ℕ) := (p.size-1)/h.totient+1
def limit (p h : ℕ) := 2*h.totient*(2^block p h-1)+h+2

theorem fits (p : ℕ) (hp : 0 < h) : p < (2^block p h)^h.totient := by
  rw [← pow_mul]
  apply Nat.size_le.mp
  have pos := Nat.totient_pos.mpr hp
  have eq := Nat.mod_add_div (p.size-1) h.totient
  have small := Nat.mod_lt (p.size-1) pos
  unfold block
  rw [mul_comm, mul_add,mul_one]
  omega

theorem size (p : ℕ) (hp : 0 < h) : (limit p h).size ≤ block p h + h.size + 2 := by
  have wide : 0 < 2^block p h := by positivity
  have t := Nat.totient_le h
  have le : 2*h.totient*(2^block p h-1) ≤ 2*h*(2^block p h-1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self h) wide
  apply Nat.size_le.mpr
  rw [pow_add,pow_add]
  unfold limit
  have le' := le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have snap := Nat.mul_le_mul_left h wide
  nlinarith

def Small (p h : ℕ) (f : ℤ[X]) :=
  f.natDegree ≤ 2*h ∧ Height f (limit p h)

theorem available (pr : p.Prime) (pos : 0 < h) (div : h ∣ p-1) :
    ∃ w : ℤ[X], Pass p h w ∧ Small p h w := by
  let : Fact p.Prime := ⟨pr⟩
  have cop : h.Coprime p := (pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pos ((Nat.le_of_dvd
      (by have := pr.one_lt;omega : 0 < p-1) div).trans_lt (by have := pr.one_lt;omega)))).symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  let y := g^((p-1)/h)
  have ord : orderOf (y:ZMod p) = h := by
    rw [orderOf_units]
    have d : h ∣ orderOf g := by rwa [hg]
    unfold y
    rw [← hg,orderOf_pow_orderOf_div (orderOf_pos g).ne' d]
  have root : IsPrimitiveRoot (y:ZMod p) h := ord ▸ IsPrimitiveRoot.orderOf (y:ZMod p)
  obtain ⟨f,nz,deg,hi,hit⟩ := vanishes (y:ZMod p) (Nat.totient_pos.mpr pos) (fits p pos)
  obtain ⟨w,ok,bound,weight⟩ := uniform pos cop root nz deg le_rfl hi hit
  rw [← two_mul] at weight
  exact ⟨w,ok,bound,weight⟩

end BitRace.LocalNorm.Short

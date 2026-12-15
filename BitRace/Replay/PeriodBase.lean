import BitRace.FoldRace

/-! A monic cyclotomic factor gives a residue constraint without
requiring the auxiliary modulus to divide the input predecessor. -/
namespace BitRace.PowerClass
open Finset Polynomial

noncomputable def period (n h : ℕ) := orderOf (n:ZMod h)

def Pass (n h : ℕ) (P : (ZMod n)[X]) :=
  1 < h ∧ n.Coprime h ∧ P.Monic ∧ P.natDegree = period n h ∧
    P ∣ cyclotomic h (ZMod n) ∧ P ∣ P.comp (X^(n%h))

def Orbit (n h y : ℕ) := ∃ i < period n h, y ≡ n^i [MOD h]

variable {n h i j : ℕ} {K : Type} [Field K] {z : K}

theorem unit_period (cop : n.Coprime h) :
    period n h = orderOf (ZMod.unitOfCoprime n cop) := by
  rw [← orderOf_units,ZMod.coe_unitOfCoprime,period]

theorem live (pos : 0 < h) (cop : n.Coprime h) : 0 < period n h := by
  let : NeZero h := ⟨pos.ne'⟩
  rw [unit_period cop]
  exact orderOf_pos _

theorem primitive (pos : 0 < h) (hz : IsPrimitiveRoot z h) (a b : ℕ) :
    z^a = z^b ↔ a ≡ b [MOD h] := by
  have t := isOfFinOrder_iff_pow_eq_one.mpr ⟨h,pos,hz.pow_eq_one⟩
  simpa only [← hz.eq_orderOf] using
    (t.pow_eq_pow_iff_modEq : z^a = z^b ↔ a ≡ b [MOD orderOf z])

theorem different (pos : 0 < h) (hz : IsPrimitiveRoot z h)
    (a : i < period n h) (b : j < period n h) (eq : z^(n^i) = z^(n^j)) : i=j := by
  have m := (primitive pos hz _ _).mp eq
  have e : (n:ZMod h)^i = (n:ZMod h)^j := by
    rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
    exact m
  exact pow_injOn_Iio_orderOf (x := (n:ZMod h)) a b e

theorem all_roots {P : K[X]} (pos : 0 < h) (hz : IsPrimitiveRoot z h)
    (move : P ∣ P.comp (X^(n%h))) (root : P.IsRoot z) (i : ℕ) :
    P.IsRoot (z^(n^i)) := by
  induction i with
  | zero => simpa using root
  | succ i ih =>
    have e := ih.dvd move
    rw [IsRoot.def,eval_comp,eval_pow,eval_X,← pow_mul] at e
    have exp : z^(n^i*(n%h)) = z^(n^(i+1)) := by
      rw [pow_succ]
      exact (primitive pos hz _ _).mpr ((Nat.mod_modEq n h).mul_left _)
    rwa [exp] at e

theorem contained {P : K[X]} {x : ℕ} (pos : 0 < h) (hz : IsPrimitiveRoot z h)
    (nonzero : P ≠ 0) (deg : P.natDegree = period n h)
    (move : P ∣ P.comp (X^(n%h))) (root : P.IsRoot z) (other : P.IsRoot (z^x)) :
    Orbit n h x := by
  classical
  let S := (range (period n h)).image (fun i => z^(n^i))
  have count : S.card = period n h := by
    unfold S
    rw [card_image_of_injOn,card_range]
    exact fun _ a _ b eq => different pos hz (mem_range.mp a) (mem_range.mp b) eq
  have inside : S ⊆ P.roots.toFinset := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (all_roots pos hz move root i))
  have all : S = P.roots.toFinset := eq_of_subset_of_card_le inside
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg.trans count.symm).le))
  have hit : z^x ∈ S := by
    rw [all,Multiset.mem_toFinset,mem_roots nonzero];exact other
  obtain ⟨i,hi,e⟩ := mem_image.mp hit
  exact ⟨i,mem_range.mp hi,(primitive pos hz _ _).mp e.symm⟩

end BitRace.PowerClass

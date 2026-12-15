import tools.e3.TenReject

/-! 同一组费马剩余在每个素因子上的容量，同时受互补因子限制。 -/
namespace BitRace.Replay.Composite.CoverOrder
open Polynomial
variable {n p q a : ℕ}

theorem complement (hp : p.Prime) (eq : n=p*q) :
    Nat.gcd (p-1) (n-1) = Nat.gcd (p-1) (q-1) := by
  subst n
  by_cases h : q=0
  · simp [h]
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr h
  have e : p*q-1 = q-1 + q*(p-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,mul_comm]
    have := Nat.le_mul_of_pos_right q hp.pos
    omega
  rw [e,Nat.gcd_add_mul_right_right]

theorem local_power (hp : p.Prime) (eq : n=p*q) (co : a.Coprime n)
    (pass : a^(n-1) ≡ 1 [MOD n]) :
    a^(Nat.gcd (p-1) (q-1)) ≡ 1 [MOD p] := by
  have dv : p ∣ n := ⟨q,eq⟩
  have f := Nat.ModEq.pow_card_sub_one_eq_one hp (co.of_dvd_right dv)
  have g := pass.of_dvd dv
  rw [← complement hp eq]
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at f g ⊢
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr f) (orderOf_dvd_iff_pow_eq_one.mpr g))

theorem roots_bound {R : Type} [CommRing R] [IsDomain R] (d : ℕ) (r : R) :
    (nthRootsFinset d r).card ≤ d := by
  classical
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots d r)

theorem capacity (hp : p.Prime) (eq : n=p*q) (hn : 1 < n) (A : Finset ℕ)
    (small : ∀ x ∈ A, x < p) (co : ∀ x ∈ A, Nat.Coprime x n)
    (pass : ∀ x ∈ A, x^(n-1) ≡ 1 [MOD n]) :
    A.card ≤ Nat.gcd (p-1) (q-1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let d := Nat.gcd (p-1) (q-1)
  have pos : 0 < d := by
    rw [show d=Nat.gcd (p-1) (n-1) from (complement hp eq).symm]
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  have incl : A.image (fun x : ℕ => (x : ZMod p)) ⊆ nthRootsFinset d (1 : ZMod p) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply (mem_nthRootsFinset pos _).mpr
    have h := local_power hp eq (co x hx) (pass x hx)
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
  have num := Finset.card_le_card incl
  have inj : Set.InjOn (fun x : ℕ => (x : ZMod p)) ↑A := by
    intro x hx y hy he
    have e := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (small x hx),ZMod.val_natCast_of_lt (small y hy)] at e
  rw [Finset.card_image_iff.mpr inj] at num
  apply num.trans
  exact roots_bound d _

theorem index_bound {b i j : ℕ} (hp : p.Prime) (eq : n=p*q) (hn : 1 < n)
    (left : p=2*b*i+1) (right : q=2*b*j+1) (A : Finset ℕ)
    (small : ∀ x ∈ A, x < p) (co : ∀ x ∈ A, Nat.Coprime x n)
    (pass : ∀ x ∈ A, x^(n-1) ≡ 1 [MOD n]) :
    A.card ≤ 2*b*Nat.gcd i j := by
  have h := capacity hp eq hn A small co pass
  rwa [left,right,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.gcd_mul_left] at h

end BitRace.Replay.Composite.CoverOrder

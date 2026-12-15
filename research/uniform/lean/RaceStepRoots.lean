import RaceStepDelta

/-! 每个短区间只容许少量差值。两个不同的指数把每个差值限制到有限个底数。 -/
namespace BitRace.PlusTrace.Step
open Polynomial Finset Replay

variable {p : ℕ} [Fact p.Prime] {t : Tree}

def base (p : ℕ) (z : Bits) : ZMod p := ((Duo.read z+1:ℕ):ZMod p)

theorem distinct (spec : Fold.Uniform p t) (hw : Fold.pick p=p.size-1)
    (hb : 36≤p.size) : Set.InjOn (base p) (↑t.leaves) := by
  have low (z : Bits) (hz : z ∈ t.leaves) : Duo.read z+1 < p := by
    have h := Duo.bound z
    rw [(spec.len _).mp hz,hw] at h
    exact lt_of_le_of_lt h (Solo.lower hb)
  intro z hz y hy he
  have eq := congrArg ZMod.val he
  simp only [base,ZMod.val_natCast,Nat.mod_eq_of_lt (low _ hz),
    Nat.mod_eq_of_lt (low _ hy)] at eq
  exact Duo.unique (((spec.len _).mp hz).trans ((spec.len _).mp hy).symm) (Nat.add_right_cancel eq)

theorem roots {d e : ℕ} (h : d<e) {u v : ZMod p} (hu : u≠0) (hv : v≠0)
    (D : Finset (ZMod p)) (S : Finset Bits) (hi : Set.InjOn (base p) (↑S))
    (hit : ∀ z ∈ S, v*base p z^e-u*base p z^d ∈ D) : S.card ≤ D.card*e := by
  classical
  let F := fun a : ZMod p => C v*X^e - C u*X^d - C a
  have hd (a : ZMod p) : (F a).natDegree=e := by
    have hl : (C u*X^d).natDegree < (C v*X^e).natDegree := by
      rwa [natDegree_C_mul hu,natDegree_C_mul hv,natDegree_X_pow,natDegree_X_pow]
    have hh := natDegree_sub_eq_left_of_natDegree_lt hl
    rw [natDegree_C_mul hv,natDegree_X_pow] at hh
    unfold F
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,hh];omega),hh]
  have hn (a : ZMod p) : F a ≠ 0 := by
    intro he
    have := hd a
    rw [he,natDegree_zero] at this
    omega
  let R := fun a => (F a).roots.toFinset
  have hm : Set.MapsTo (base p) (↑S) (↑(D.biUnion R)) := by
    intro z hz
    refine mem_biUnion.mpr ⟨_,hit z hz,Multiset.mem_toFinset.mpr ((mem_roots (hn _)).mpr ?_)⟩
    simp [IsRoot,F]
  apply (card_le_card_of_injOn _ hm hi).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ D, e := sum_le_sum fun a _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd a).le)
    _ = _ := by rw [sum_const,smul_eq_mul]

end BitRace.PlusTrace.Step

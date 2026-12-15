import BitRace.Replay.ResidueRoster

/-! A verifier checks endpoint signs of consecutive forward
differences. Between sampled points this excludes all hidden roots. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {P : ℤ[X]} {x y u v b l d i : ℕ}

noncomputable def step (P : ℤ[X]) := taylor 1 P - P

theorem at_step (P : ℤ[X]) (x : ℕ) :
    (step P).eval (x:ℤ) = P.eval ((x+1:ℕ):ℤ) - P.eval (x:ℤ) := by
  rw [step,eval_sub,taylor_eval,Nat.cast_add,Nat.cast_one]

theorem drops (deg : P.natDegree ≤ d+1) : (step P).natDegree ≤ d := by
  have h : (step P).natDegree ≤ P.natDegree := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_taylor,max_self]
  by_contra! no
  have e : P.natDegree = (step P).natDegree := by omega
  have eq : (step P).coeff P.natDegree = 0 := by
    rw [step,coeff_sub,coeff_taylor_natDegree,leadingCoeff,sub_self]
  rw [e,coeff_natDegree,leadingCoeff_eq_zero] at eq
  rw [eq,natDegree_zero] at no
  omega

def Tracks (P : ℤ[X]) (l b : ℕ) :=
  (∀ u v : ℕ, l ≤ u → u ≤ v → v ≤ b → P.eval (u:ℤ) ≤ P.eval (v:ℤ)) ∨
  (∀ u v : ℕ, l ≤ u → u ≤ v → v ≤ b → P.eval (v:ℤ) ≤ P.eval (u:ℤ))

def Side (P : ℤ[X]) (l b : ℕ) :=
  (∀ x : ℕ, l ≤ x → x ≤ b → 0 ≤ P.eval (x:ℤ)) ∨
  (∀ x : ℕ, l ≤ x → x ≤ b → P.eval (x:ℤ) ≤ 0)

theorem Side.tracks (h : Side (step P) l b) : Tracks P l b := by
  rcases h with up|down
  · left
    intro u v lo hu hi
    induction v,hu using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv ih =>
      have t := up v (by omega) (by omega)
      rw [at_step] at t
      exact (ih (by omega)).trans (sub_nonneg.mp t)
  · right
    intro u v lo hu hi
    induction v,hu using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv ih =>
      have t := down v (by omega) (by omega)
      rw [at_step] at t
      exact (sub_nonpos.mp t).trans (ih (by omega))

theorem Tracks.side (h : Tracks P l b) (same : 0 ≤ P.eval (l:ℤ)*P.eval (b:ℤ)) :
    Side P l b := by
  rcases mul_nonneg_iff.mp same with ⟨a,c⟩|⟨a,c⟩
  · left
    intro x lo hi
    rcases h with up|down
    · exact a.trans (up l x le_rfl lo hi)
    · exact c.trans (down x b lo hi le_rfl)
  · right
    intro x lo hi
    rcases h with up|down
    · exact (up x b lo hi le_rfl).trans c
    · exact (down l x le_rfl lo hi).trans a

def Steady (P : ℤ[X]) (d l b : ℕ) :=
  ∀ i ≤ d, 0 ≤ (step^[i] P).eval (l:ℤ)*(step^[i] P).eval (b:ℤ)

theorem Steady.tracks (deg : P.natDegree ≤ d) (s : Steady P d l b) : Tracks P l b := by
  induction d generalizing P with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    left
    intro u v _ _ _
    rw [e,eval_C,eval_C]
  | succ d ih =>
    have sub : Steady (step P) d l b := by
      intro i hi
      simpa only [Function.iterate_succ_apply] using s (i+1) (by omega)
    exact ((ih (drops deg) sub).side (sub 0 (Nat.zero_le _))).tracks

theorem Steady.out (deg : P.natDegree ≤ d) (s : Steady P d l b)
    (strong : 0 < P.eval (l:ℤ)*P.eval (b:ℤ)) (lo : l ≤ x) (hi : x ≤ b) :
    ¬ P.IsRoot (x:ℤ) := by
  intro root
  change P.eval (x:ℤ) = 0 at root
  rcases s.tracks deg with up|down
  · have a := up _ _ le_rfl lo hi
    have c := up _ _ lo hi le_rfl
    rcases mul_pos_iff.mp strong with h|h <;> omega
  · have a := down _ _ le_rfl lo hi
    have c := down _ _ lo hi le_rfl
    rcases mul_pos_iff.mp strong with h|h <;> omega

end BitRace.ClassBox

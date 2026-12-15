import LucasBraidField

/-! 单靠双迹先排除重复素因子，再用一个非零保护量。 -/
namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDeltaFast
variable {n k j l h : ℕ}

def width (k : ℕ) := 8*7^(k+1)
def Exclude (n k : ℕ) := ∀ d : ℕ, 1<d → d ∣ n → d ≡ 1 [MOD width k] → False

theorem smaller (k : ℕ) : width k ∣ rank 1 k :=
  mul_dvd_mul (by decide : (8:ℕ) ∣ 2^(1+3)) (dvd_refl _)

theorem finish (gt : 1<n) (div : width k ∣ n+1) (cut : Exclude n k)
    (z : ZMod n) (visible : z≠0)
    (loc : ∀ (p : ℕ) (_ : p.Prime) (dv : p ∣ n),
      rank 1 k ∣ p*p-1 ∧ (ZMod.castHom dv (ZMod p) z ≠ 0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1)) : n.Prime := by
  have flat (p : ℕ) (pr : p.Prime) (dv : p ∣ n) : n.factorization p≤1 := by
    by_contra! bad
    have d := (pr.pow_dvd_iff_le_factorization (n:=n) (by omega)).mpr
      (show 2≤n.factorization p by omega)
    rw [sq] at d
    have h := pr.one_lt
    exact cut (p*p) (by nlinarith) d
      ((Nat.modEq_iff_dvd' (by nlinarith : 1≤p*p)).mpr ((smaller k).trans (loc p pr dv).1)).symm
  let : NeZero n := ⟨by omega⟩
  have v : ¬ n ∣ z.val^1 := by
    rw [pow_one,←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val];exact visible
  obtain ⟨p,pr,dv,nz⟩ := (LucasPivot.radical gt flat z.val).mp v
  have good : ZMod.castHom dv (ZMod p) z≠0 := by
    rw [←ZMod.natCast_zmod_val z,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff];exact nz
  have dir := ((loc p pr dv).2 good).imp (fun u => (smaller k).trans u) (fun u => (smaller k).trans u)
  by_contra bad
  obtain ⟨v,hv⟩ := dv
  have hv' : 1<v := by
    by_contra! r
    interval_cases v
    · simp at hv;omega
    · simp at hv;exact bad (hv.symm ▸ pr)
  obtain ⟨x,hx,_,dx,ex⟩ := complementary hv pr.one_lt hv' div dir
  exact cut x hx dx ex

theorem sound (gt : 1<n) (div : width k ∣ n+1) (cut : Exclude n k)
    (X Y : ZMod n) (ok : gate k X Y=0) (visible : guard (front k X)≠0) :
    n.Prime := by
  have cp : n.Coprime (width k) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right div
  have loc (p : ℕ) (pr : p.Prime) (dv : p ∣ n) :
      rank 1 k ∣ p*p-1 ∧ (ZMod.castHom dv (ZMod p) (guard (front k X)) ≠ 0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
    have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
    exact project pr dv
      (by intro e;apply no;rw [e];exact dvd_mul_of_dvd_left (by decide) _)
      (by intro e;apply no;rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
      X Y ok
  exact finish gt div cut _ visible loc

theorem original (bnd : LucasSparseEnd.Bound j l h) (rel : j+l=k+1)
    (shape : n+1=width k*(3*(2*7^j)^2*width k+197*(2*7^j))) : Exclude n k := by
  rintro x hx ⟨y,xy⟩ dir
  apply LucasSparseEnd.noPair bnd rfl _ shape hx xy dir
  unfold width;rw [←rel,pow_add];ring

theorem monic (bnd : 3≤l) (rel : j+l=k+1)
    (shape : n+1=width k*((2*7^j)^2*width k+211*(2*7^j))) : Exclude n k := by
  rintro x hx ⟨y,xy⟩ dir
  apply LucasSparseUnit.noPair bnd rfl _ shape hx xy dir
  unfold width;rw [←rel,pow_add];ring
end LucasBraid

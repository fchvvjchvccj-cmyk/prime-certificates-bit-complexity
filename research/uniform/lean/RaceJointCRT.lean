import RaceCreditBundle

/-! 负侧锚点只见证一个素因子。正侧同号约束可将两个因子定向，再逐行排除。 -/
namespace BitRace.OrbitEnd.Joint
open Credit

def Signs (n H : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → H ∣ p-1 ∨ H ∣ p+1

variable {n F H R p q : ℕ}

def Aligned (n F H : ℕ) := 1<F ∧ F ∣ n-1 ∧ ∃ p : ℕ,
  p.Prime ∧ p ∣ n ∧ F ∣ p-1 ∧ (H ∣ p-1 ∨ H ∣ p+1)

theorem align (base : Anchor n F) (s : Signs n H) : Aligned n F H := by
  obtain ⟨b,d,p,hp,dv,hf⟩ := base
  exact ⟨b,d,p,hp,dv,hf,s p hp dv⟩

theorem orient (hp : 1<p) (hq : 1<q) (dv : H ∣ p*q+1)
    (s : H ∣ p-1 ∨ H ∣ p+1) :
    (H ∣ p-1 ∧ H ∣ q+1) ∨ (H ∣ q-1 ∧ H ∣ p+1) := by
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at eq
  rcases s with a|a
  · left
    refine ⟨a,?_⟩
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr a
    rw [Nat.cast_sub hp.le,Nat.cast_one,sub_eq_zero] at e
    rw [e,one_mul] at eq
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
    exact eq
  · right
    refine ⟨?_,a⟩
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr a
    rw [Nat.cast_add,Nat.cast_one,eq_neg_iff_add_eq_zero.symm] at e
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hq.le,Nat.cast_one]
    rw [e,neg_one_mul] at eq
    linear_combination -eq

theorem factors (two : 2≤n) (base : Aligned n F H) (dv : H ∣ n+1)
    (bad : ¬ n.Prime) :
    ∃ x y : ℕ, n=x*y ∧ 1<x ∧ 1<y ∧ F ∣ x-1 ∧ H ∣ x-1 ∧ F ∣ y-1 ∧ H ∣ y+1 := by
  obtain ⟨_,div,p,hp,hd,hf,hs⟩ := base
  obtain ⟨q,e⟩ := hd
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  have hqf : F ∣ q-1 := by
    have h : p ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hf).symm
    have he : n ≡ q [MOD F] := by simpa [←e] using h.mul_right q
    exact (Nat.modEq_iff_dvd' hq.le).mp (((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr div).trans he)
  rw [e] at dv
  rcases orient hp.one_lt hq dv hs with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨p,q,e,hp.one_lt,hq,hf,a,hqf,b⟩
  · exact ⟨q,p,e.trans (Nat.mul_comm _ _),hq,hp.one_lt,hqf,a,hf,b⟩

def skip (n M r : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (¬ r ∣ n) && skip n M (r+M) k

theorem afterSkip {M y k : ℕ} (dy : y ∣ n) (lo : R≤y) (step : M ∣ y-R)
    (ok : skip n M R k=true) : R+k*M≤y := by
  induction k generalizing R with
  | zero => simpa using lo
  | succ k ih =>
    rw [skip,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ne : R≠y := by intro h;exact ok.1 (h.symm ▸ dy)
    have le := Nat.le_of_dvd (by omega : 0<y-R) step
    have dd : M ∣ y-(R+M) := by rw [←Nat.sub_sub];exact Nat.dvd_sub step (dvd_refl M)
    have h := ih (by omega) dd ok.2
    rw [Nat.succ_mul]
    omega

theorem lower {k : ℕ} (two : 2≤n) (base : Aligned n F H) (dv : H ∣ n+1)
    (cp : F.Coprime H) (r : 1<R) (small : R<F*H)
    (u : F ∣ R-1) (v : H ∣ R+1) (ok : skip n (F*H) R k=true) (bad : ¬ n.Prime) :
    (F*H+1)*(R+k*(F*H))≤n := by
  obtain ⟨x,y,e,hx,hy,xf,xh,yf,yh⟩ := factors two base dv bad
  have a := Nat.le_of_dvd (by omega : 0<x-1) (cp.mul_dvd_of_dvd_of_dvd xf xh)
  have c : R ≡ y [MOD F*H] := by
    rw [←cp.lcm_eq_mul,Nat.modEq_and_modEq_iff_modEq_lcm.symm]
    refine ⟨((Nat.modEq_iff_dvd' r.le).mpr u).symm.trans ((Nat.modEq_iff_dvd' hy.le).mpr yf),?_⟩
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr v).trans
      (Nat.modEq_zero_iff_dvd.mpr yh).symm)
  have b : R≤y := by
    have h : R=y%(F*H) := (Nat.mod_eq_of_lt small).symm.trans c
    exact h.le.trans (Nat.mod_le _ _)
  have d : y ∣ n := ⟨x,e.trans (Nat.mul_comm _ _)⟩
  rw [e]
  exact Nat.mul_le_mul (by omega) (afterSkip d b ((Nat.modEq_iff_dvd' b).mp c) ok)

end BitRace.OrbitEnd.Joint

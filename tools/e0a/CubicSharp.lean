import CubicFrob

/-! 使用整除所得的短商恢复最小可能因子，保留全部取整边界。 -/
namespace BitRace.CubicGate.Actual

def stride (n : ℕ) := if n%2=1 then 2 else 1

theorem window {n d D p q F : ℕ} (fd : F ∣ d) (e : n=p*q) (hp : 1<p) (hq : 1<q)
    (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n) (hor : orbit n d p) (lo : D≤d) :
    ∃ x : ℕ, 1<x ∧ x ∣ n ∧ x≤n/(stride n*D+1) ∧ D≤phi x ∧
      (x ≡ n [MOD F] ∨ x ≡ n^2 [MOD F]) := by
  obtain ⟨x,y,z,eq,hx,div,lt,hz,casez⟩ := rearrange e hp hq ns hd hor
  have dd := (Nat.modEq_iff_dvd' lt.le).mp hz.symm
  have low := Nat.le_of_dvd (by omega : 0<y-z) dd
  have gap : stride n * D + 1 ≤ y := by
    unfold stride
    split
    next hn =>
      have g := (oddGap eq hx lt hz casez hd hn).2
      omega
    next => omega
  have sm : x≤n/(stride n * D + 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<stride n*D+1)).mpr
    exact (Nat.mul_le_mul_left _ gap).trans_eq eq.symm
  have b := Nat.le_of_dvd (by unfold phi; omega : 0<phi x) div
  refine ⟨x,hx,⟨y,eq⟩,sm,lo.trans b,?_⟩
  rcases casez with f|f
  · left
    rw [eq]
    rw [f] at hz
    simpa using (hz.symm.mul_left x).of_dvd fd
  right
  rw [f] at hz
  have a : n ≡ x^2 [MOD d] := by rw [eq,sq]; exact hz.mul_left _
  have t : (x^2)^2 ≡ x [MOD d] := by
    rw [show (x^2)^2=x^3*x by ring]
    simpa using (cube div).mul_right x
  exact (t.symm.trans (a.pow 2).symm).of_dvd fd

theorem impossible {n d D p q : ℕ} (e : n=p*q) (hp : 1<p) (hq : 1<q)
    (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n) (hor : orbit n d p) (lo : D≤d) :
    D ≤ phi (n/(stride n * D + 1)) := by
  obtain ⟨x,_,_,sm,b,_⟩ := window (dvd_refl d) e hp hq ns hd hor lo
  apply le_trans b
  unfold phi
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left sm 2) sm) 1

theorem sharp {n d D : ℕ} (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n)
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n d p) (lo : D≤d)
    (cut : phi (n/(stride n*D+1)) < D) : n.Prime := by
  obtain ⟨p,pr,⟨q,e⟩,hor⟩ := wit
  have q0 : q≠0 := by intro z; subst q; apply ns 0; simpa using e
  by_cases hq : q=1
  · rwa [e,hq,mul_one]
  exact (not_lt_of_ge (impossible e pr.one_lt (by omega) ns hd hor lo) cut).elim

/-- 无需分解余因子的二幂证据。三次单位根额外提供因子三。 -/
theorem block {n C r k : ℕ} (dv : C ∣ phi n) (rp : r.Prime) (rc : r ∣ C)
    (rn : ¬ r ∣ 3) (z : ZMod r) (half : z^(2^k) = -1) :
    3*2^(k+1)<r := by
  have : Fact r.Prime := ⟨rp⟩
  have rd := dvd_trans rc dv
  have ne : (n : ZMod r) ≠ 1 := by
    intro e
    have h : (phi n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    unfold phi at h
    push_cast at h
    rw [e] at h
    apply rn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination h
  have h3 : (n : ZMod r)^3=1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (cube rd)
    push_cast at h
    exact h
  have od : orderOf (n : ZMod r) = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one h3) with h|h
    · have u := pow_orderOf_eq_one (n : ZMod r)
      rw [h,pow_one] at u
      exact (ne u).elim
    exact h
  have nn : (n : ZMod r) ≠ 0 := by intro h; simp [h] at h3
  have d3 := ZMod.orderOf_dvd_card_sub_one nn
  rw [od] at d3
  have hl := rp.one_lt
  have tw : (2 : ZMod r) ≠ 0 := by
    have h : 2<r := by omega
    simpa using (show ((2:ℕ) : ZMod r) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) h)
  have top : z^(2^(k+1)*1)=1 := by rw [mul_one,pow_succ,pow_mul,half]; ring
  have nz : z≠0 := by intro h; rw [h,zero_pow (by positivity)] at top; exact zero_ne_one top
  have dz : 2^(k+1) ∣ orderOf z := by
    apply force (orderOf_dvd_of_pow_eq_one top)
    intro l pr lf dl
    have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow lf)
    have h := orderOf_dvd_iff_pow_eq_one.mp dl
    rw [e,mul_one,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),half] at h
    apply tw
    linear_combination -h
  have cp : Nat.Coprime 3 (2^(k+1)) := Nat.Coprime.pow_right _ (by decide)
  have bound := Nat.le_of_dvd (by omega : 0<r-1)
    (cp.mul_dvd_of_dvd_of_dvd d3 (dvd_trans dz (ZMod.orderOf_dvd_card_sub_one nz)))
  omega

/-- 从同一域根上的检验和余因子二幂证据到最终判素。 -/
theorem certify {K : Type*} [Field K] {a b c : K} {n p C F k : ℕ}
    (ns : ∀ j : ℕ, n≠j*j) (pr : p.Prime) (dv : p ∣ n)
    (split : phi n=F*C) (fp : 0<F) (nc : ¬ 3 ∣ C)
    (h : a^n=b) (g : b^n=c) (unit : a*b*c=1)
    (fr : a^p=a ∨ a^p=b ∨ a^p=c)
    (drop : ∀ l : ℕ, l.Prime → l ∣ F → a^(F*C/l) ≠ 1)
    (more : a^F≠1)
    (z : ℕ) (half : ∀ r : ℕ, r.Prime → r ∣ C → (z : ZMod r)^(2^k) = -1)
    (cut : phi (n/(stride n*(F*(3*2^(k+1)+1))+1)) < F*(3*2^(k+1)+1)) :
    n.Prime := by
  have bound : ∀ r : ℕ, r.Prime → r ∣ C → 3*2^(k+1)+1≤r := by
    intro r rp rc
    have rn : ¬ r ∣ 3 := by
      intro e
      have eq := (Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 3)).mp e
      exact nc (eq ▸ rc)
    exact block (show C ∣ phi n from ⟨F,by rw [split,mul_comm]⟩) rp rc rn _ (half r rp rc)
  obtain ⟨hd,ho,_,lo⟩ := partialOrder split fp h g unit fr drop more bound
  exact sharp ns hd ⟨p,pr,dv,ho⟩ lo cut

end BitRace.CubicGate.Actual

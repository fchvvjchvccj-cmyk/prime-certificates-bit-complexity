import CubicActual

/-! 辅助模数上的阶强迫最小素因子变大。 -/
namespace BitRace.CubicGate.Actual
variable {n p q d r H : ℕ}

/-- 局部阶超过最小素因子时，另一个因子必须超过这个阶。 -/
theorem cross (e : n=p*q) (lp : p≤q) (hp : 1<p) (ns : ∀ a : ℕ, n≠a*a)
    (hd : d ∣ phi n) (hor : orbit n d p) (big : p<d) :
    d ∣ phi p ∧ d<q := by
  have no : ¬p ≡ 1 [MOD d] := by
    intro h
    change p%d=1%d at h
    rw [Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (by omega : 1<d)] at h
    omega
  refine ⟨root hd (hor.resolve_left no),?_⟩
  rcases partner e (cop hd) (cube hd) hor with a|a|a
  · exact (no a).elim
  · have hv := (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp a.symm
    have := Nat.le_of_dvd (by omega : 0<q-1) hv
    omega
  have ne : p≠q := by intro h; subst q; exact ns p e
  have hv := (Nat.modEq_iff_dvd' lp).mp (a.1.trans a.2.symm)
  have := Nat.le_of_dvd (by omega : 0<q-p) hv
  omega

def LocalOrder (n p : ℕ) := ∃ d : ℕ, 1<d ∧ d ∣ phi n ∧ orbit n d p

theorem link (two : 1<n) (ns : ∀ a : ℕ, n≠a*a) (pos : 1≤H)
    (size : n ≤ H*(H-1)^2)
    (loc : ∀ p : ℕ, p.Prime → p ∣ n → LocalOrder n p)
    (aux : ∀ r : ℕ, r.Prime → r ∣ phi n → ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ H*t<r) :
    n.Prime := by
  let p := n.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ n := Nat.minFac_dvd n
  obtain ⟨d,dd,hd,hor⟩ := loc p pr dv
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨t,tp,tn,lb⟩ := aux r rp (dvd_trans rd hd)
  have pt : p≤t := Nat.minFac_le_of_dvd tp.one_lt tn
  have pd : H*p<d := lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left H pt) lb)
    (Nat.le_of_dvd (by omega) rd)
  obtain ⟨q,e⟩ := dv
  have pp := pr.one_lt
  have qp : 0<q := Nat.pos_of_mul_pos_left (by omega : 0<p*q)
  by_cases one : q=1
  · rwa [e,one,mul_one]
  have pq : p≤q := Nat.minFac_le_of_dvd (by omega) (show q ∣ n from ⟨p,by rw [e,mul_comm]⟩)
  have pg : p<d := lt_of_le_of_lt (Nat.le_mul_of_pos_left p pos) pd
  obtain ⟨dvd,dq⟩ := cross e pq pp ns hd hor pg
  have up := Nat.le_of_dvd (by unfold phi; omega : 0<phi p) dvd
  have hsmall : H-1 ≤ p := by
    unfold phi at up
    by_contra! hz
    have hs : p+2≤H := by omega
    nlinarith
  have hh := Nat.mul_le_mul_left H (Nat.pow_le_pow_left hsmall 2)
  have hq := Nat.mul_lt_mul_of_pos_left (lt_trans pd dq) pr.pos
  nlinarith

variable {F C B : ℕ}

/-- 已知部分与余因子可以不互素。 -/
theorem force (hd : d ∣ F*C) (drop : ∀ l : ℕ, l.Prime → l ∣ F → ¬ d ∣ F*C/l) :
    F ∣ d := by
  obtain ⟨a,ha⟩ := hd
  have ca : F.Coprime a := by
    by_contra h
    obtain ⟨l,pr,lf,la⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    apply drop l pr lf
    apply Nat.dvd_div_of_mul_dvd
    rw [ha,mul_comm l d]
    exact Nat.mul_dvd_mul_left d la
  exact ca.dvd_of_dvd_mul_right (by rw [← ha]; exact dvd_mul_right F C)

theorem rough (cp : 0<C) (fp : 0<F) (hd : d ∣ F*C) (fd : F ∣ d) (more : ¬ d ∣ F)
    (h : ∀ r : ℕ, r.Prime → r ∣ C → B≤r) : F*B ≤ d := by
  obtain ⟨a,rfl⟩ := fd
  have ac : a ∣ C := Nat.dvd_of_mul_dvd_mul_left fp hd
  have an : a ≠ 1 := by intro e; subst a; simp at more
  obtain ⟨l,pr,dv⟩ := Nat.exists_prime_and_dvd an
  have ap : 0<a := by
    by_contra! le
    have : a=0 := by omega
    subst a
    simp at ac
    omega
  exact Nat.mul_le_mul_left _ ((h l pr (dvd_trans dv ac)).trans (Nat.le_of_dvd ap dv))

/-- 在每个辅助素因子上，只需一个乘法元素，其阶含 H 并严格大于 H。 -/
theorem auxiliary (rp : r.Prime) (hp : 0<H) (np : 0<n)
    (z : ZMod r) (top : z^(H*n)=1)
    (drop : ∀ l : ℕ, l.Prime → l ∣ H → z^(H*n/l)≠1)
    (more : z^H≠1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ H*t<r := by
  have : Fact r.Prime := ⟨rp⟩
  have nz : z≠0 := by
    intro zero
    rw [zero,zero_pow (by positivity)] at top
    exact zero_ne_one top
  have dv := orderOf_dvd_of_pow_eq_one top
  have hf := force dv (fun l pr dl e => drop l pr dl (orderOf_dvd_iff_pow_eq_one.mp e))
  obtain ⟨k,hk⟩ := hf
  have kn : k ∣ n := Nat.dvd_of_mul_dvd_mul_left hp (hk ▸ dv : H*k ∣ H*n)
  have ne : k≠1 := by
    intro h
    rw [h,mul_one] at hk
    exact more (hk ▸ pow_orderOf_eq_one z)
  obtain ⟨t,pt,dt⟩ := Nat.exists_prime_and_dvd ne
  have rt := ZMod.orderOf_dvd_card_sub_one nz
  rw [hk] at rt
  have l := Nat.le_of_dvd (by have := rp.one_lt; omega : 0<r-1)
    (dvd_trans (Nat.mul_dvd_mul_left H dt) rt)
  have hr := rp.one_lt
  exact ⟨t,pt,dvd_trans dt kn,by omega⟩

theorem paired (two : 1<n) (ns : ∀ a : ℕ, n≠a*a) (pos : 1≤H)
    (size : n ≤ H*(H-1)^2)
    (loc : ∀ p : ℕ, p.Prime → p ∣ n → LocalOrder n p)
    (z : ℕ)
    (test : ∀ r : ℕ, r.Prime → r ∣ phi n →
      (z : ZMod r)^(H*n)=1 ∧
      (∀ l : ℕ, l.Prime → l ∣ H → (z : ZMod r)^(H*n/l)≠1) ∧
      (z : ZMod r)^H≠1) :
    n.Prime := by
  apply link two ns pos size loc
  intro r rp dv
  obtain ⟨a,b,c⟩ := test r rp dv
  exact auxiliary rp pos (by omega) _ a b c

end BitRace.CubicGate.Actual

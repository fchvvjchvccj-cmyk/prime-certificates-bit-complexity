import CubicGate

/-! 未知实际阶的合数上界。只使用一个落在同步轨道中的素因子。 -/
namespace BitRace.CubicGate.Actual

def phi (n : ℕ) := n^2+n+1
variable {n p q d x y : ℕ}

theorem cube (hd : d ∣ phi n) : n^3 ≡ 1 [MOD d] := by
  have z : phi n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hd
  have h := (z.mul_left n).add_right 1
  have e : n*phi n+1=n^3+phi n := by unfold phi; ring
  rw [e,mul_zero,zero_add] at h
  exact (show n^3 ≡ n^3+phi n [MOD d] by simpa using z.symm.add_left (n^3)).trans h

theorem cop (hd : d ∣ phi n) : n.Coprime d := by
  apply Nat.Coprime.of_dvd_right hd
  unfold phi
  rw [show n^2+n+1=1+(n+1)*n by ring]
  simp

theorem root (hd : d ∣ phi n) (hx : x ≡ n [MOD d] ∨ x ≡ n^2 [MOD d]) :
    d ∣ phi x := by
  apply Nat.modEq_zero_iff_dvd.mp
  have z := Nat.modEq_zero_iff_dvd.mpr hd
  rcases hx with h|h
  · exact (((h.pow 2).add h).add_right 1).trans z
  have t : (n^2)^2 ≡ n [MOD d] := by
    rw [show (n^2)^2=n^3*n by ring]
    simpa using (cube hd).mul_right n
  unfold phi at *
  rw [add_comm (n^2) n] at z
  exact ((((h.pow 2).trans t).add h).add_right 1).trans z

theorem rearrange (e : n=p*q) (hp : 1<p) (hq : 1<q)
    (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n) (hor : orbit n d p) :
    ∃ x y z : ℕ, n=x*y ∧ 1<x ∧ d ∣ phi x ∧ z<y ∧ y ≡ z [MOD d] ∧ (z=1 ∨ z=x) := by
  rcases partner e (cop hd) (cube hd) hor with a|a|a
  · have v : q ≡ n [MOD d] := by rw [e]; simpa using a.symm.mul_right q
    exact ⟨q,p,1,by rw [e,mul_comm],hq,root hd (.inl v),hp,a,.inl rfl⟩
  · have v : p ≡ n [MOD d] := by rw [e]; simpa using a.symm.mul_left p
    exact ⟨p,q,1,e,hp,root hd (.inl v),hq,a,.inl rfl⟩
  have ne : p≠q := by intro h; subst q; exact ns p e
  rcases ne.lt_or_gt with l|l
  · exact ⟨p,q,p,e,hp,root hd (.inr a.1),l,a.2.trans a.1.symm,.inr rfl⟩
  exact ⟨q,p,q,by rw [e,mul_comm],hq,root hd (.inr a.2),l,a.1.trans a.2.symm,.inr rfl⟩

theorem estimate {a b c : ℕ} (e : n=x*y) (hd : d ∣ phi x) (ha : 0<a)
    (bound : a*phi x ≤ b*x^2) (gap : c*d<y) :
    a*c^2*d^3 < b*n^2 := by
  have hu := Nat.le_of_dvd (by unfold phi; omega : 0<phi x) hd
  have bp : 0<b*x^2 := lt_of_lt_of_le (Nat.mul_pos ha (by unfold phi; omega)) bound
  calc
    _ = a*d*(c*d)^2 := by ring
    _ ≤ b*x^2*(c*d)^2 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hu).trans bound)
    _ < b*x^2*y^2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left gap (by decide)) bp
    _ = _ := by rw [e]; ring

theorem oddGap {z : ℕ} (eq : n=x*y) (hx : 1<x) (lt : z<y) (hz : y ≡ z [MOD d])
    (casez : z=1 ∨ z=x) (hd : d ∣ phi n) (hn : n%2=1) : 3≤x ∧ 2*d<y := by
  have dd := (Nat.modEq_iff_dvd' lt.le).mp hz.symm
  rw [eq,Nat.mul_mod] at hn
  have xy : x%2=1 ∧ y%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one x with a|a
    · simp [a] at hn
    rcases Nat.mod_two_eq_zero_or_one y with b|b
    · simp [b] at hn
    exact ⟨a,b⟩
  have nd : d%2=1 := by
    obtain ⟨k,hk⟩ := hd
    have odd : phi n%2=1 := by
      have on : n%2=1 := by rw [eq,Nat.mul_mod]; exact hn
      unfold phi
      simp [sq,Nat.add_mod,Nat.mul_mod,on]
    rw [hk,Nat.mul_mod] at odd
    rcases Nat.mod_two_eq_zero_or_one d with a|a
    · simp [a] at odd
    exact a
  have ne : y-z≠d := by omega
  have gap : 2*d<y := by
    obtain ⟨k,hk⟩ := dd
    have kh : 2≤k := by
      by_contra! small
      interval_cases k <;> simp at hk <;> omega
    have h := Nat.mul_le_mul_left d kh
    rw [mul_comm d 2] at h
    omega
  exact ⟨by omega,gap⟩

theorem both (e : n=p*q) (hp : 1<p) (hq : 1<q)
    (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n) (hor : orbit n d p) :
    4*d^3 < 7*n^2 ∧ (n%2=1 → 36*d^3 < 13*n^2) := by
  obtain ⟨x,y,z,eq,hx,div,lt,hz,casez⟩ := rearrange e hp hq ns hd hor
  have zp : 0<z := by omega
  have dd := (Nat.modEq_iff_dvd' lt.le).mp hz.symm
  have low := Nat.le_of_dvd (by omega : 0<y-z) dd
  constructor
  · have h : 4*phi x ≤ 7*x^2 := by unfold phi; nlinarith
    simpa using estimate eq div (by decide : 0<4) h (by omega : 1*d<y)
  intro hn
  obtain ⟨hx3,gap⟩ := oddGap eq hx lt hz casez hd hn
  have h : 9*phi x ≤ 13*x^2 := by
    unfold phi
    nlinarith
  exact estimate eq div (by decide : 0<9) h gap

theorem prime {D : ℕ} (ns : ∀ a : ℕ, n≠a*a) (hd : d ∣ phi n)
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n d p) (lo : D≤d)
    (big : 7*n^2 ≤ 4*D^3 ∨ (n%2=1 ∧ 13*n^2 ≤ 36*D^3)) : n.Prime := by
  obtain ⟨p,pr,⟨q,e⟩,hor⟩ := wit
  have q0 : q≠0 := by intro z; subst q; apply ns 0; simpa using e
  by_cases hq : q=1
  · rwa [e,hq,mul_one]
  obtain ⟨g,h⟩ := both e pr.one_lt (by omega) ns hd hor
  have hle := Nat.pow_le_pow_left lo 3
  rcases big with u|⟨odd,u⟩
  · omega
  have := h odd
  omega

end BitRace.CubicGate.Actual

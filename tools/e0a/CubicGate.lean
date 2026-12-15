import Mathlib

/-! 三次轨道的两种因子配对。只需一个素因子落在同步轨道上。 -/
namespace BitRace.CubicGate
open Nat

def orbit (n M p : ℕ) := p ≡ 1 [MOD M] ∨ p ≡ n [MOD M] ∨ p ≡ n^2 [MOD M]

variable {p q n M A B : ℕ}

theorem lift (hp : p ≡ 1 [MOD M]) (hq : B*q ≡ A [MOD M]) :
    A*p + B*q ≡ A + B*(p*q) [MOD M^2] := by
  rw [Nat.modEq_iff_dvd] at *
  push_cast at *
  rw [pow_two]
  convert mul_dvd_mul hp hq using 1
  ring

theorem diagonal {s : ℕ} (hp : p ≡ s [MOD M]) (hq : q ≡ s [MOD M]) :
    s*(p+q) ≡ p*q + s^2 [MOD M^2] := by
  rw [Nat.modEq_iff_dvd] at *
  push_cast at *
  rw [pow_two]
  convert mul_dvd_mul hp hq using 1
  ring

theorem bound (e : n=p*q) (hp : M<p) (hq : M<q)
    (h : (A+B)*n<M^3) : A*p+B*q < M^2 := by
  apply lt_of_mul_lt_mul_left (a := M) _ (Nat.zero_le _)
  calc
    M*(A*p+B*q) = A*(p*M)+B*(M*q) := by ring
    _ ≤ A*n+B*n := by
      rw [e]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq.le))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp.le))
    _ < M*M^2 := by rw [← add_mul,← pow_succ']; exact h

def clear (n A B t : ℕ) := ∀ x y : ℕ, 1<x → 1<y → n=x*y → A*x+B*y ≠ t

theorem unequal (e : n=p*q) (hp : M<p) (hq : M<q) (hm : 1<M)
    (h : (A+B)*n<M^3)
    (hr : B*n ≡ A [MOD M]) (h1 : p ≡ 1 [MOD M])
    (test : clear n A B ((A+B*n)%(M^2))) : False := by
  have h2 : B*q ≡ A [MOD M] := by
    rw [e] at hr
    exact (show B*q ≡ B*(p*q) [MOD M] by
      simpa using ((h1.symm.mul_right q).mul_left B)).trans hr
  have hz := lift h1 h2
  rw [← e] at hz
  exact test p q (by omega) (by omega) e
    ((Nat.mod_eq_of_lt (bound e hp hq h)).symm.trans hz)

theorem partner (e : n=p*q) (hc : n.Coprime M) (h3 : n^3 ≡ 1 [MOD M])
    (hor : orbit n M p) :
    p ≡ 1 [MOD M] ∨ q ≡ 1 [MOD M] ∨ (p ≡ n^2 [MOD M] ∧ q ≡ n^2 [MOD M]) := by
  have cp := hc.of_dvd_left (show p ∣ n from ⟨q,e⟩)
  rcases hor with h|h|h
  · exact .inl h
  · right; left
    apply Nat.ModEq.cancel_left_of_coprime cp.symm
    rw [← e,mul_one]
    exact h.symm
  right; right
  refine ⟨h,Nat.ModEq.cancel_left_of_coprime cp.symm ?_⟩
  rw [← e]
  apply Nat.ModEq.trans _ (h.symm.mul_right (n^2))
  rw [← pow_add, show 2+2=3+1 by decide,pow_succ]
  simpa using h3.symm.mul_right n

theorem wide {x : ℕ} (hm : 1<M) (hx : 1<x) (h : x ∣ n)
    (hc : n.Coprime M) (hr : orbit n M x) (tiny : ¬ (n%M ∣ n)) (tiny' : ¬ (n^2%M ∣ n)) : M<x := by
  have ne : x ≠ M := by
    intro he
    have hh := hc.of_dvd_left h
    rw [he,Nat.coprime_self] at hh
    omega
  by_contra! he
  have e : x < M := by omega
  rcases hr with hr|hr|hr
  · change x%M=1%M at hr
    rw [Nat.mod_eq_of_lt hm] at hr
    rw [Nat.mod_eq_of_lt e] at hr
    omega
  · apply tiny
    rw [← (show x%M=n%M from hr)]
    rwa [Nat.mod_eq_of_lt e]
  apply tiny'
  rw [← (show x%M=n^2%M from hr)]
  rwa [Nat.mod_eq_of_lt e]

theorem sound (hn : 1<n) (hm : 1<M) (hc : n.Coprime M) (h3 : n^3 ≡ 1 [MOD M])
    (hab : 2 ≤ A+B) (h : (A+B)*n<M^3) (hr : B*n ≡ A [MOD M])
    (tiny : ¬ (n%M ∣ n)) (tiny' : ¬ (n^2%M ∣ n))
    (inv : ℕ) (hi : inv*n^2 ≡ 1 [MOD M^2])
    (test : clear n A B ((A+B*n)%(M^2)))
    (test' : clear n 1 1 ((inv*(n+(n^2)^2))%(M^2)))
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n M p) : n.Prime := by
  obtain ⟨p,pr,⟨q,e⟩,hor⟩ := wit
  have pp := pr.one_lt
  have qq : 0<q := Nat.pos_of_mul_pos_left (show 0<p*q by omega)
  by_cases one : q=1
  · rwa [e,one,mul_one]
  have hp := wide hm pp (show p ∣ n from ⟨q,e⟩) hc hor tiny tiny'
  have eq : n=q*p := by rw [e,mul_comm]
  have alt := partner e hc h3 hor
  have qo : orbit n M q := by
    rcases alt with u|u|u
    · right; left; rw [e]; simpa using u.symm.mul_right q
    · exact .inl u
    exact .inr (.inr u.2)
  have hq := wide hm (show 1<q by omega) (show q ∣ n from ⟨p,eq⟩) hc qo tiny tiny'
  exfalso
  rcases alt with u|u|u
  · exact unequal e hp hq hm h hr u test
  · exact unequal eq hq hp hm h hr u test
  have hh : (1+1)*n<M^3 := lt_of_le_of_lt (Nat.mul_le_mul_right n hab) h
  have z := (diagonal u.1 u.2).mul_left inv
  rw [← e,← mul_assoc] at z
  have z' := (hi.symm.mul_right (p+q)).trans z
  rw [one_mul] at z'
  apply test' p q pp (by omega) e
  have hb := bound e hp hq hh
  simp only [one_mul] at hb ⊢
  exact (Nat.mod_eq_of_lt hb).symm.trans z'

/-- 判别式开平方后只需核对两种符号。 -/
theorem square {x y t : ℕ} (e : n=x*y) (eq : A*x+B*y=t) :
    let z := Nat.sqrt (t^2-4*A*B*n)
    t^2=4*A*B*n+z^2 ∧
    ((2*A*x=t+z ∧ 2*B*y+z=t) ∨ (2*B*y=t+z ∧ 2*A*x+z=t)) := by
  subst n t
  generalize h : Nat.sqrt ((A*x+B*y)^2-4*A*B*(x*y)) = z
  have aux (u v : ℕ) (hv : v ≤ u) : (u+v)^2-4*u*v=(u-v)^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_of_eq_add (show (v+k+v)^2=k^2+4*(v+k)*v by ring)]
  rw [show 4*A*B*(x*y)=4*(A*x)*(B*y) by ring] at *
  have ge (u v : ℕ) (hv : v ≤ u) : 4*u*v ≤ (u+v)^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
    nlinarith
  dsimp only
  rcases le_total (B*y) (A*x) with hle|hle
  · rw [aux _ _ hle,sq,Nat.sqrt_eq] at h
    subst z
    constructor
    · have hx := aux _ _ hle
      have hg := ge _ _ hle
      omega
    left
    rw [mul_assoc,mul_assoc]
    omega
  · rw [add_comm,show 4*(A*x)*(B*y)=4*(B*y)*(A*x) by ring,aux _ _ hle,sq,Nat.sqrt_eq] at h
    subst z
    constructor
    · have hx := aux _ _ hle
      rw [add_comm (A*x),show 4*(A*x)*(B*y)=4*(B*y)*(A*x) by ring]
      have hg := ge _ _ hle
      omega
    right
    rw [mul_assoc,mul_assoc]
    omega

/-- 大模数直接排除真因子。 -/
theorem large (hn : 1<n) (size : 2*n+1<M) (div : M ∣ n^2+n+1)
    (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n M p) : n.Prime := by
  obtain ⟨p,hp,dv,h⟩ := wit
  have pl := Nat.le_of_dvd (by omega : 0<n) dv
  have pp := hp.one_lt
  rcases h with h|h|h
  · change p%M=1%M at h
    rw [Nat.mod_eq_of_lt (by omega : p<M),Nat.mod_eq_of_lt (by omega : 1<M)] at h
    omega
  · change p%M=n%M at h
    rw [Nat.mod_eq_of_lt (by omega : p<M),Nat.mod_eq_of_lt (by omega : n<M)] at h
    exact h ▸ hp
  have z := (h.add_right n).add_right 1
  change (p+n+1)%M=(n^2+n+1)%M at z
  rw [Nat.mod_eq_zero_of_dvd div, Nat.mod_eq_of_lt (by omega : p+n+1<M)] at z
  omega

/-- 二进制逐平方并逐次装卸两份 b 位坐标的费用障碍。 -/
theorem traffic {b L : ℕ} (hb : 256 ≤ b) (nb : 2^(b-1) ≤ n)
    (u : A < 2^(L+1)) (v : B < 2^(L+1)) (e : M=A^2+A*B+B^2)
    (h : (A+B)*n<M^3) : 3*b^2 < 4*(4*b*L) := by
  have hm : M ≤ (A+B)^2 := by rw [e]; nlinarith
  have pos : 0<M := Nat.pos_of_ne_zero (by intro z; simp [z] at h)
  have h1 : n^2 < M^5 := by
    apply lt_of_mul_lt_mul_left (a := M) _ (Nat.zero_le _)
    calc
      M*n^2 ≤ (A+B)^2*n^2 := Nat.mul_le_mul_right _ hm
      _ = ((A+B)*n)^2 := by ring
      _ < (M^3)^2 := Nat.pow_lt_pow_left h (by decide)
      _ = M*M^5 := by ring
  have h2 : A+B < 2^(L+2) := by rw [pow_succ]; omega
  have h3 : 2^((b-1)*2) < 2^((L+2)*2*5) := by
    rw [pow_mul,pow_mul 2 ((L+2)*2),pow_mul]
    exact lt_trans (lt_of_le_of_lt (Nat.pow_le_pow_left nb 2) h1)
      (Nat.pow_lt_pow_left (lt_of_le_of_lt hm (Nat.pow_lt_pow_left h2 (by decide))) (by decide))
  have len := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h3
  have hl : 3*b < 16*L := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_left hl (by omega : 0<b)]

end BitRace.CubicGate

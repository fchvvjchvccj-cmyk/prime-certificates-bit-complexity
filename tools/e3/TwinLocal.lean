import Mathlib
namespace BitRace.Twin

theorem choose_prime (D : ℤ) (n : ℕ) (hn : 0 < n) (neg : jacobiSym D n = -1) :
    ∃ p, p.Prime ∧ p ∣ n ∧ jacobiSym D p = -1 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp at neg
  | prime p hp => exact ⟨p,hp,dvd_rfl,neg⟩
  | mul a b ia ib =>
    have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    have hb : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    let : NeZero a := ⟨ha.ne'⟩
    let : NeZero b := ⟨hb.ne'⟩
    rw [jacobiSym.mul_right] at neg
    by_cases h : jacobiSym D a = -1
    · obtain ⟨p,hp,d,x⟩ := ia ha h
      exact ⟨p,hp,dvd_mul_of_dvd_left d _,x⟩
    have t : jacobiSym D b = -1 := by
      rcases jacobiSym.trichotomy D a with e|e|e <;> simp_all
    obtain ⟨p,hp,d,x⟩ := ib hb t
    exact ⟨p,hp,dvd_mul_of_dvd_right d _,x⟩

variable {F : Type} [Field F] {g d : F} {p n k : ℕ}
theorem relations (hn : g*(d-g)=d) (hd : d≠0) :
    g^2=d*(g-1) ∧ (g-1)*(d-g-1)=1 ∧
    (g-1)+(d-g-1)=d-2 ∧ g⁻¹+(d-g)⁻¹=1 := by
  have e := mul_ne_zero_iff.mp (hn.symm ▸ hd : g*(d-g)≠0)
  refine ⟨by linear_combination -hn,by linear_combination hn,by ring,?_⟩
  field_simp [e.1,e.2]
  linear_combination -hn

theorem powers (hp : 3 ≤ p) (ho : Odd p) (fr : g^p=d-g)
    (hn : g*(d-g)=d) (hd : d≠0) (leg : d^(p/2) = -1) :
    g^(p+1)=d ∧ (g-1)^(p+1)=1 ∧ g^(p-1)=(g-1)⁻¹ ∧
    g^((p^2-1)/2) = -1 ∧ (g-1)^((p+1)/2) = -1 := by
  obtain ⟨sq,u,_,_⟩ := relations hn hd
  have norm : g^(p+1)=d := by rw [pow_succ',fr,hn]
  have a : g^(p-1)*(g-1)=1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one,← norm]
    rw [← mul_assoc, mul_comm (g^(p+1)),mul_assoc,show g^(p+1)*(g-1)=g^2 by rw [norm,sq],
      ← pow_add,show p-1+2=p+1 by omega]
  have an := (mul_ne_zero_iff.mp (show (g-1)*(d-g-1)≠0 by rw [u];exact one_ne_zero)).1
  have e : g^(p-1)=(g-1)⁻¹ := by
    apply mul_right_cancel₀ an
    rw [a,inv_mul_cancel₀ an]
  have z : (p^2-1)/2 = (p+1)*(p/2) ∧ (p^2-1)/2=(p-1)*((p+1)/2) := by
    obtain ⟨t,rfl⟩ := ho
    constructor
    · rw [show (2*t+1)/2=t by omega,show (2*t+1)^2-1=(2*t+1+1)*t*2 by
        apply Nat.sub_eq_of_eq_add;ring,Nat.mul_div_cancel _ (by decide)]
    · rw [show (2*t+1+1)/2=t+1 by omega,show (2*t+1)^2-1=2*t*(t+1)*2 by
        apply Nat.sub_eq_of_eq_add;ring,Nat.mul_div_cancel _ (by decide),Nat.add_sub_cancel]
  have w : g^((p^2-1)/2) = -1 := by rw [z.1,pow_mul,norm,leg]
  have v := w
  rw [z.2,pow_mul,e,inv_pow,inv_eq_iff_eq_inv,inv_neg,inv_one] at v
  have o : (g-1)^(p+1) = 1 := by
    conv_lhs => rw [show p+1=(p+1)/2*2 by rw [Nat.odd_iff] at ho;omega,pow_mul,v]
    ring
  exact ⟨norm,o,e,w,v⟩

theorem full_two {x : F} {m : ℕ} (hm : 0 < m) (hm2 : Even m)
    (ne : (-1:F) ≠ 1) (h : x^(m/2) = -1) :
    orderOf x ∣ m ∧ (orderOf x).factorization 2 = m.factorization 2 := by
  have e : m/2*2=m := by rw [Nat.even_iff] at hm2;omega
  have a : orderOf x ∣ m := orderOf_dvd_iff_pow_eq_one.mpr (by
    conv_lhs => rw [← e,pow_mul,h]
    ring)
  have b := Nat.pos_of_dvd_of_pos a hm
  have c := (Nat.factorization_le_iff_dvd b.ne' hm.ne').mpr a
  refine ⟨a,le_antisymm (c 2) (le_of_not_gt ?_)⟩
  intro gt
  have dd : orderOf x ∣ m/2 := by
    apply (Nat.factorization_le_iff_dvd b.ne' (by omega)).mp
    intro r
    have g := congrArg (fun u : ℕ => u.factorization r) e
    simp only [Nat.factorization_mul (show m/2≠0 by omega) (by decide : (2:ℕ)≠0),
      Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply] at g
    by_cases z : 2=r
    · subst r;simp at g;omega
    · simpa [← g,z] using c r
  exact ne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dd))

theorem match_power (nEq : n=p+(p-1)*k) (fr : g^p=d-g)
    (ng : g≠0) (e : g^(p-1)=(g-1)⁻¹) :
    g^n=d-g ↔ (g-1)^k=1 := by
  rw [nEq,pow_add,pow_mul,e,inv_pow,← fr]
  rw [mul_eq_left₀ (pow_ne_zero _ ng),inv_eq_one]
end BitRace.Twin

import tools.e3.TwinLocal
namespace BitRace.Twin

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem conjugate (hp : 3 ≤ p) (x d g : F) (h : g*(d-g)=d)
    (a : x^p=x) (b : d^p=d) (c : d-4=x^2) (leg : d^(p/2) = -1) :
    g^p=d-g := by
  have po := (Fact.out (p:=p.Prime)).eq_two_or_odd.resolve_left (by omega)
  have eq : (2*g-d)^2 = d*x^2 := by rw [← c];linear_combination -4*h
  have e : (2*g-d)^p = -(2*g-d) := by
    calc
      _ = ((2*g-d)^2)^(p/2)*(2*g-d) := by rw [← pow_mul,← pow_succ,show 2*(p/2)+1=p by omega]
      _ = d^(p/2)*(x^(p-1))*(2*g-d) := by rw [eq,mul_pow,← pow_mul,show 2*(p/2)=p-1 by omega]
      _ = _ := by
        by_cases z : x=0
        · rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
          rw [eq_zero_of_pow_eq_zero eq];ring
        have r : x^(p-1)=1 := by
          apply mul_right_cancel₀ z
          rw [← pow_succ,Nat.sub_add_cancel (by omega),a,one_mul]
        rw [leg,r];ring
  have two : (2:F)≠0 := by
    have a : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
    simpa using (mt (CharP.cast_eq_zero_iff F p 2).mp a)
  rw [two_mul,sub_pow_char,add_pow_char,b] at e
  apply mul_left_cancel₀ two
  linear_combination e

theorem selected_power (D : ℤ) (neg : jacobiSym D p = -1) :
    (D:F)^(p/2) = -1 := by
  have h := legendreSym.eq_pow p D
  rw [jacobiSym.legendreSym.to_jacobiSym,neg,Int.cast_neg,Int.cast_one] at h
  simpa using congrArg (ZMod.castHom (dvd_refl p) F) h.symm

theorem simultaneous (hp : 3 ≤ p) (x d g : F) (h : g*(d-g)=d)
    (a : x^p=x) (b : d^p=d) (c : d-4=x^2) (leg : d^(p/2) = -1) :
    g^p=d-g ∧ (orderOf g).factorization 2=(p^2-1).factorization 2 ∧
    (orderOf d).factorization 2=(p-1).factorization 2 ∧
    (orderOf (g-1)).factorization 2=(p+1).factorization 2 := by
  have po := (Fact.out (p:=p.Prime)).eq_two_or_odd.resolve_left (by omega)
  have f := conjugate hp x d g h a b c leg
  have hd : d≠0 := by
    intro z
    rw [z,zero_pow (by omega : p/2≠0)] at leg
    exact neg_ne_zero.mpr one_ne_zero leg.symm
  obtain ⟨_,_,_,m,t⟩ := powers hp (Nat.odd_iff.mpr po) f h hd leg
  have ne : (-1:F) ≠ 1 := by
    intro e
    have a : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by push_cast;linear_combination -e)
    have := Nat.le_of_dvd (by decide : 0 < 2) a
    omega
  have z : 1 < p^2 := by nlinarith
  have u : p^2%2=1 := by rw [pow_two,Nat.mul_mod,po]
  rw [show p/2=(p-1)/2 by omega] at leg
  exact ⟨f,(full_two (by omega) (Nat.even_iff.mpr (by omega)) ne m).2,
    (full_two (by omega) (Nat.even_iff.mpr (by omega)) ne leg).2,
    (full_two (by omega) (Nat.even_iff.mpr (by omega)) ne t).2⟩
end BitRace.Twin

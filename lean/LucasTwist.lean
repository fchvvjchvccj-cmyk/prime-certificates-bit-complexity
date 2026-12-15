import LucasPeriods

namespace LucasPeriods
variable {K : Type} [Field K] {r w v : K} {p k : ℕ}

theorem shift (h : IsPrimitiveRoot r 13) (q : p%13=11 ∨ p%13=6) :
    D (r^p)= -D r ∧
    (if p%13=11 then A (r^p)=B r ∧ B (r^p)=C r ∧ C (r^p)=A r
     else A (r^p)=C r ∧ B (r^p)=A r ∧ C (r^p)=B r) := by
  have e := (periods h).1
  unfold A B C at e
  have red (i j : ℕ) (a : i%13=j%13) : r^i=r^j := pow_eq_pow_of_modEq (n:=13) a h.pow_eq_one
  rcases q with a|a
  · rw [red p 11 a,ite_eq_left a]
    simp only [A,B,C,D,←pow_mul,red (11*2) 9 rfl,red (11*3) 7 rfl,red (11*4) 5 rfl,
      red (11*5) 3 rfl,red (11*6) 1 rfl,red (11*7) 12 rfl,red (11*8) 10 rfl,
      red (11*9) 8 rfl,red (11*10) 6 rfl,red (11*11) 4 rfl,red (11*12) 2 rfl]
    exact ⟨by linear_combination 2*e,by ring,by ring,by ring⟩
  rw [red p 6 a,ite_eq_right (by omega)]
  simp only [A,B,C,D,←pow_mul,red (6*2) 12 rfl,red (6*3) 5 rfl,red (6*4) 11 rfl,
    red (6*5) 4 rfl,red (6*6) 10 rfl,red (6*7) 3 rfl,red (6*8) 9 rfl,
    red (6*9) 2 rfl,red (6*10) 8 rfl,red (6*11) 1 rfl,red (6*12) 7 rfl]
  exact ⟨by linear_combination 2*e,by ring,by ring,by ring⟩

variable [Fact p.Prime] [CharP K p]

theorem twist (h : IsPrimitiveRoot r 13) (m : w*v=1) (s : w+v= -1)
    (wp : w^p=v) (vp : v^p=w) (q : p%13=11 ∨ p%13=6) :
    D r ^ p= -D r ∧
    G r w v ^ p=(if p%13=11 then w else v)*G r v w ∧
    G r v w ^ p=(if p%13=11 then v else w)*G r w v := by
  obtain ⟨d,z⟩ := shift h q
  have ww : w^2=v := by linear_combination w*s-m-s
  have vv : v^2=w := by linear_combination v*s-m-s
  constructor
  · rw [←frobenius_def]
    unfold D at d ⊢
    simp only [map_add,map_mul,map_pow,map_ofNat,map_one,frobenius_def]
    exact d
  have f (x y : K) : G r x y ^ p=G (r^p) (x^p) (y^p) := by
    rw [←frobenius_def p]
    simp only [G,A,B,C,map_add,map_mul,map_pow,frobenius_def]
  rw [f,f,wp,vp]
  unfold G
  split at z
  · next a =>
      obtain ⟨e,u,t⟩ := z
      rw [ite_eq_left a,ite_eq_left a,e,u,t]
      exact ⟨by linear_combination -B r*m-C r*ww,by linear_combination -B r*m-C r*vv⟩
  next a =>
    obtain ⟨e,u,t⟩ := z
    rw [ite_eq_right a,ite_eq_right a,e,u,t]
    exact ⟨by linear_combination -B r*vv-C r*m,by linear_combination -B r*ww-C r*m⟩

end LucasPeriods

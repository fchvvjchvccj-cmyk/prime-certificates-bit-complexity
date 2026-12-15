import RayIdeal
/-! 十二终点的域上完备性与任意截点的可靠性。 -/
namespace BitRace.Ray
theorem listCover {R : Type*} [CommRing R] [IsDomain R] {t h v : R}
    (e : h^4+1=h^2) (b : h=3*t^2) (hit : v^12= -1) :
    ∃ i : ℕ, i<12 ∧ v=root t h^(2*i+1) := by
  let z := root t h
  have c : z^12= -1 := (sparse e b).2.2.2.2.2
  have a : z^2=h := square e b
  have d (i : ℕ) (l : i<6) (f : v^2=(z^(2*i+1))^2) :
      ∃ j : ℕ, j<12 ∧ v=z^(2*j+1) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with w|w
    · exact ⟨i,by omega,w⟩
    refine ⟨i+6,by omega,?_⟩
    rw [show 2*(i+6)+1=12+(2*i+1) by omega,pow_add,c,w,neg_one_mul]
  have y := Plus.sixValues e (v:=v^2) (by rw [←pow_mul];exact hit)
  have f : h^3-h=h^5 := by linear_combination -h*e
  rw [f] at y
  have k (i : ℕ) : (z^(2*i+1))^2=h^(2*i+1) := by
    rw [←pow_mul,mul_comm _ 2,pow_mul,a]
  have r : h^6= -1 := by linear_combination (h^2+1)*e
  rcases y with y|y|y|y|y|y
  · apply d 0 (by decide);rw [k,y];ring
  · apply d 3 (by decide);rw [k,y,show 2*3+1=6+1 by decide,pow_add,r];ring
  · apply d 1 (by decide);rw [k,y]
  · apply d 4 (by decide);rw [k,y,show 2*4+1=6+3 by decide,pow_add,r];ring
  · apply d 2 (by decide);rw [k,y]
  · apply d 5 (by decide);rw [k,y,show 2*5+1=6+5 by decide,pow_add,r];ring

theorem cut {n H m j : ℕ} (h : H=3*4^(m+2)) (shape : n+H^2=H^4+1)
    (x : ZMod n) (l : j≤2*(m+2))
    (hit : four (2^(m+2)) (H:ZMod n) (x^(2^(4*(m+2)-3-j)))) : n.Prime := by
  apply sound h shape (x^(2^(2*(m+2)-j)))
  rw [←pow_mul,show 2*4^m=2^(2*m+1) by rw [pow_succ,pow_mul];ring,←pow_add,
    show 2*(m+2)-j+(2*m+1)=4*(m+2)-3-j by omega]
  exact hit
end BitRace.Ray

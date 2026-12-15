import MultiMargin

/-! 全一数的互补因子在模八下异号，除去共同主项后至少有一个商是四的倍数。 -/
namespace BitRace.OrbitEnd.Multi
open Credit Replay.Composite ShapeTest.Power

variable {b n F x y : ℕ}

theorem four (not4 : ¬4 ∣ F) (dv : 8 ∣ F*x) : 4 ∣ x := by
  have le : Nat.gcd 8 F ∣ 2 := by
    have a := Nat.gcd_dvd_left 8 F
    have h := Nat.gcd_dvd_right 8 F
    generalize Nat.gcd 8 F = d at *
    have s := Nat.le_of_dvd (by decide : 0<8) a
    interval_cases d <;> first | decide | exact (by contradiction) |
      exact (not4 ((by decide : 4 ∣ _) |>.trans h)).elim
  have g : 8 ∣ Nat.gcd 8 F * x := by
    rw [←Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right 8 x) dv
  have r := g.trans (Nat.mul_dvd_mul_right le x)
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp r

theorem shape (big : 3≤b) (odd : Odd b) (base : Anchor (ones b) F)
    (bad : ¬(ones b).Prime) :
    ∃ i y : ℕ, 0 < i ∧ 0<y ∧ ones b=(4*i*F+1)*(y*F+1) := by
  have hn : 8≤2^b := Nat.pow_le_pow_right (by decide : 0<2) big
  have low : 2≤ones b := by unfold ones;omega
  have ev : 8 ∣ 2^b := pow_dvd_pow 2 big
  have h8 : ones b%8=7 := by unfold ones;omega
  obtain ⟨_,div,p,hp,dv,hf⟩ := base
  have not4 : ¬4 ∣ F := fun h => (by omega : ¬4 ∣ ones b-1) (h.trans div)
  have sign := DuoGate.mod_eight hp odd dv
  obtain ⟨q,e⟩ := dv
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  have pq : q%8=1 ∨ p%8=1 := by
    rw [e,Nat.mul_mod] at h8
    rcases sign with s | s
    · exact .inr s
    rw [s] at h8
    omega
  have qf : F ∣ q-1 := by
    have h : p ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hf).symm
    have he : ones b ≡ q [MOD F] := by simpa [←e] using h.mul_right q
    exact (Nat.modEq_iff_dvd' hq.le).mp (((Nat.modEq_iff_dvd' (by omega : 1≤ones b)).mpr div).trans he)
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := qf
  have := hp.one_lt
  have xp : 0<x := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at hx;omega)
  have yp : 0<y := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at hy;omega)
  rcases pq with s|s
  · obtain ⟨i,rfl⟩ := four not4 (by rw [←hy];omega : 8 ∣ F*y)
    refine ⟨i,x,by omega,xp,?_⟩
    rw [mul_comm (4*i) F,mul_comm x F,←hy,←hx,Nat.sub_add_cancel hq.le,
      Nat.sub_add_cancel hp.one_lt.le,mul_comm,e]
  obtain ⟨i,rfl⟩ := four not4 (by rw [←hx];omega : 8 ∣ F*x)
  refine ⟨i,y,by omega,yp,?_⟩
  rw [mul_comm (4*i) F,mul_comm y F,←hx,←hy,Nat.sub_add_cancel hp.one_lt.le,
    Nat.sub_add_cancel hq.le,e]

end BitRace.OrbitEnd.Multi

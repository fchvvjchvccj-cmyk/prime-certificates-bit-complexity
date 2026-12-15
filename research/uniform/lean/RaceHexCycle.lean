import RaceHexIdeal

/-! 不借助有限域原根，直接从六次方程推出每个正则根的六周期轨道和共同方向。 -/
namespace BitRace.Hex
variable {K : Type} [Field K] {x t : K}

def gam (x : K) := (2*x-1)/(x+1)

theorem safe (h : sextic t x=0) (three : (3:K)≠0) : x+1≠0 := by
  intro e
  rw [eq_neg_of_add_eq_zero_left e,pole] at h
  exact pow_ne_zero 3 three (by linear_combination -h)

theorem stays (h : sextic t x=0) (three : (3:K)≠0) (j : ℕ) :
    sextic t (gam^[j] x)=0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 6 (safe ih three))
    rw [move _ _ _ (by have f := safe ih three;unfold gam at *;field_simp),ih,mul_zero]

theorem sixRoots (h : sextic t x=0) (three : (3:K)≠0) (i : Fin 6) :
    lin x (gam^[i.val] x) i=0 := by
  have e (j : ℕ) : (gam^[j] x+1)*gam^[j+1] x=2*gam^[j] x-1 := by
    have f := safe (stays h three j) three
    rw [Function.iterate_succ_apply' gam j]
    unfold gam at *
    field_simp
  have a : (x+1)*gam^[1] x=2*x-1 := e 0
  have b : x*gam^[2] x=x-1 := by
    apply mul_left_cancel₀ three
    linear_combination (x+1)*e 1 - (gam^[2] x-2)*a
  have c : (2*x-1)*gam^[3] x=x-2 := by linear_combination x*e 2 - (gam^[3] x-2)*b
  have d : (x-1)*gam^[4] x= -1 := by
    apply mul_left_cancel₀ three
    linear_combination (2*x-1)*e 3 - (gam^[4] x-2)*c
  have f : (2-x)*gam^[5] x=x+1 := by linear_combination -(x-1)*e 4 + (gam^[5] x-2)*d
  fin_cases i
  · exact sub_self x
  · exact sub_eq_zero.mpr a
  · exact sub_eq_zero.mpr b
  · exact sub_eq_zero.mpr c
  · exact eq_neg_iff_add_eq_zero.mp d
  · exact sub_eq_zero.mpr f

theorem free (h : sextic t x=0) (two : (2:K)≠0) (three : (3:K)≠0)
    (reg : t^2-t+1≠0) (i : Fin 6) (hi : i≠0) : gam^[i.val] x≠x := by
  intro eq
  have a := sixRoots h three i
  rw [eq] at a
  have b : x^2-x+1=0 := by
    fin_cases i <;> simp [lin] at a hi
    · linear_combination a
    · linear_combination a
    · apply mul_left_cancel₀ two;linear_combination a
    · linear_combination a
    · linear_combination -a
  have r := cross x t x b
  rw [h,mul_zero,sub_self,zero_pow (by decide : 6≠0),mul_zero,zero_sub,neg_eq_zero] at r
  have v : (x-(1-x))^2= -3 := by linear_combination 4*b
  have w : x-(1-x)≠0 := by
    intro e;rw [e] at v;apply three;linear_combination v
  have t₁ := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (pow_ne_zero _ w))
  exact reg (t₁.symm ▸ b)

theorem direction {p : ℕ} [Fact p.Prime] [CharP K p] (t x : K) (fix : t^p=t)
    (root : sextic t x=0) (three : (3:K)≠0) :
    ∃ i : Fin 6, ∀ j : ℕ, (gam^[j] x)^p=gam^[i.val] (gam^[j] x) := by
  obtain ⟨i,v⟩ := frob t x fix root three
  have r := sixRoots root three i
  have e : x^p=gam^[i.val] x := by
    generalize gam^[i.val] x=y at *
    fin_cases i <;> simp [lin,sub_eq_zero] at v r
    · exact v.trans r.symm
    · exact mul_left_cancel₀ (safe root three) (v.trans r.symm)
    · exact mul_left_cancel₀ (by intro z;rw [z] at r;simp at r) (v.trans r.symm)
    · apply mul_left_cancel₀ _ (v.trans r.symm)
      intro z;rw [z] at r;apply three;linear_combination 2*r+z
    · apply mul_left_cancel₀ _ (show (x-1)*x^p=(x-1)*y by linear_combination v-r)
      intro z;rw [z] at r;simp at r
    · apply mul_left_cancel₀ _ (v.trans r.symm)
      intro z;rw [z] at r;apply three;linear_combination -r+z
  refine ⟨i,fun j => ?_⟩
  have f (a : K) : (gam a)^p=gam (a^p) := by
    change frobenius K p (gam a)=gam (frobenius K p a)
    simp [gam,map_ofNat]
  rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,←e]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',f,ih]
end BitRace.Hex

import BitRace.Replay.Composite.DyadicPlan

namespace BitRace.Replay.Composite.Dyadic

open Radix Radix.Pre
noncomputable section

variable {n p r : ℕ}

theorem unique (ho : n%2 = 1) (hn : 1 < n) {u : ℕ}
    (he : n = 2^(r+1)*(2*u+1)+1) : factor n = 2^(r+1) := by
  obtain ⟨_,_,_,i,v,hi,hv⟩ := spec ho hn
  have le (a b x y : ℕ) (h : 2^a*(2*x+1) = 2^b*(2*y+1)) : a ≤ b := by
    by_contra! hh
    have hd : 2^(b+1) ∣ 2^a*(2*x+1) := dvd_mul_of_dvd_left (pow_dvd_pow 2 hh) _
    rw [h,pow_succ] at hd
    have : 2 ∣ 2*y+1 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
    omega
  rw [hi] at hv ⊢
  have h : 2^(i+1)*(2*v+1) = 2^(r+1)*(2*u+1) := by omega
  exact congrArg (fun j : ℕ => 2^j) (le_antisymm (le _ _ _ _ h) (le _ _ _ _ h.symm))

def exampleN (r : ℕ) := (2^(r+1)+1)*(2*2^(r+1)+1)

theorem family (hr : 1 ≤ r) :
    (exampleN r)%2 = 1 ∧ r < (exampleN r).size ∧ factor (exampleN r) = 2^(r+1) ∧
      hit (exampleN r) = true ∧ ¬ (exampleN r).Prime := by
  let f := 2^(r+1)
  have hf : 4 ≤ f := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ r+1 by omega)
  have he : exampleN r = f*(2*(f+1)+1)+1 := by unfold exampleN f; ring
  have hl := Nat.le_mul_of_pos_right f (by omega : 0 < 2*(f+1)+1)
  have ho : exampleN r % 2 = 1 := by
    rw [he,show f*(2*(f+1)+1) = 2*(2^r*(2*(f+1)+1)) by unfold f; rw [pow_succ]; ring]
    omega
  have hn : 1 < exampleN r := by omega
  have hq : factor (exampleN r) = f := unique ho hn he
  have hm : (exampleN r-1)%f = 0 := by rw [← hq]; exact (spec ho hn).2.2.1
  have ht : hit (exampleN r) = true := by
    rw [hit,output,hq,ite_eq_left hm,Radix.result,Digits.test_iff]
    apply hit_of_range (x := 1) (y := 2) (by omega) (identity (by omega) hm)
      (by decide) (by decide) _ (by omega) (by omega)
    rw [he]
    ring
  have hw : 2^r < f := Nat.pow_lt_pow_right (by decide) (by omega : r < r+1)
  exact ⟨ho,Nat.lt_size.mpr (by omega),hq,ht,Pre.sound (by omega) (by omega) ht⟩

theorem cube (hp : p.Prime) (ho : p^3%2 = 1) : hit (p^3) = false := by
  have hn : 1 < p^3 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨hf,_,hm,r,_,hr,_⟩ := spec ho hn
  have hc : (factor (p^3)).Coprime (p^2+p+1) := by
    rw [hr]
    apply Nat.Coprime.pow_left
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have h : (p^2+p+1)%2 = 1 := by
      rw [Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod]
      rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with h|h <;> rw [h]
    omega
  have hd : factor (p^3) ∣ (p-1)*(p^2+p+1) := by
    rw [show (p-1)*(p^2+p+1) = p^3-1 by
      rw [Nat.sub_mul,one_mul]
      have : p*(p^2+p+1) = p^3+(p^2+p) := by ring
      omega]
    exact Nat.dvd_of_mod_eq_zero hm
  obtain ⟨D,hD⟩ := hc.dvd_of_dvd_mul_right hd
  have he : p = factor (p^3)*D+1 := by have := hp.one_lt; omega
  have hpos : 0 < D := by
    by_contra! h
    have := hp.one_lt
    rw [show D = 0 by omega,mul_zero] at he
    omega
  rw [hit,output,ite_eq_left hm,Bool.eq_false_iff]
  exact mt Digits.test_iff.mp (cube_miss hp hf he (identity (by omega) hm) (by positivity : 0 < D^2))

variable {K k : ℕ} [NeZero K] {A V : Type} [Fintype V] {W : Screen.Filter A}
  (B : Backend K W V) (e : Addr (Core K A V ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem early (hK : 13764 ≤ K) (hr : 2*K ≤ r) (c : Bits) :
    ((plan B).plan.machine e).ans (exampleN r) c = (false,[]) ∧
    ((plan B).plan.machine e).v (exampleN r) c < CM.V (exampleN r).size := by
  obtain ⟨ho,hl,_,ht,_⟩ := family (by omega : 1 ≤ r)
  exact caught B e ho hK (by omega) (by simp [ht]) c

/-- 即使联合固定轮筛和稀疏筛，也存在任意长、确实进入后端的奇合数。 -/
theorem late {m : ℕ} [NeZero m]
    (B : Backend K (Screen.join (Screen.wheel m) Sparse.guard) V)
    (e : Addr (Core K (Screen.Reg m × Sparse.Phase) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (b : ℕ) :
    ∃ p : ℕ, p.Prime ∧ b < (p^3).size ∧ ¬ (p^3).Prime ∧
      ∀ c : Bits, ((plan B).plan.machine e).v (p^3) c =
        setup K (p^3) + 2 + (work K (p^3) + (B.tree (p^3)).time c) := by
  obtain ⟨p,_,_,_,hp,_,_,_,hl,ho,hn,hw,_⟩ := escape m b 0 (NeZero.pos m)
  have hm : ¬ (Screen.join (Screen.wheel m) Sparse.guard).blocks (p^3) := by
    rw [Screen.join_iff,Screen.wheel_iff ho]
    exact not_or.mpr ⟨hw,Sparse.miss_cube hp.one_lt ho⟩
  exact ⟨p,hp,hl,hn,fun c => by rw [clock B e ho]; simp [blocked,hp.ne_one,hm,cube hp ho]⟩

end
end BitRace.Replay.Composite.Dyadic

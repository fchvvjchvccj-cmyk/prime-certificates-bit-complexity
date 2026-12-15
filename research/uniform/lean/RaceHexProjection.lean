import RaceHexAction

/-! 两列互补投影。只比较联合降阶结果，不求离散对数。 -/
namespace BitRace.Hex
open Finset
variable {n M C l : ℕ} {G : Type} [CommGroup G] {σ : G →* G} {x : G}

theorem transfer {a : V} (h : x^n=σ x) (p : x^M=1)
    (d : (M:ℤ) ∣ ev n a) : act σ x a=1 := by
  rw [evaluate σ x h]
  exact orderOf_dvd_iff_zpow_eq_one.mp
    ((Int.ofNat_dvd.mpr (orderOf_dvd_of_pow_eq_one p)).trans d)

theorem drop {a : V} (h : x^n=σ x) (p : x^M=1)
    (d : (M:ℤ) ∣ (M/l:ℕ)-ev n a) : act σ x a=x^(M/l) := by
  rw [evaluate σ x h,←zpow_natCast,zpow_eq_zpow_iff_modEq,Int.modEq_iff_dvd]
  exact (Int.ofNat_dvd.mpr (orderOf_dvd_of_pow_eq_one p)).trans d

theorem two {a b : V} (h : x^n=σ x) (cycle : (σ : G → G)^[6] x=x)
    (d : (C:ℤ) ∣ ev n a) (w : V) (eq : con C=b+mix a w) (k : ℕ) :
    ((act σ x a)^k=1 ∧ (act σ x b)^k=1) ↔ (x^C)^k=1 := by
  have r (v : V) : (act σ x v)^k=act σ (x^k) v := by
    rw [evaluate σ x h,evaluate σ (x^k) (n:=n)
      (by rw [pow_right_comm,h,map_pow]),←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  have u (j : ℕ) : (σ : G → G)^[j] (x^k)=((σ : G → G)^[j] x)^k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,map_pow,Function.iterate_succ_apply']
  rw [r,r,pow_right_comm x]
  have aux (ok : act σ (x^k) a=1) : (x^k)^C=act σ (x^k) b := by
    rw [←con_act σ];exact short σ _ (by rw [u,cycle]) ok w eq
  constructor
  · rintro ⟨ok,t⟩;exact (aux ok).trans t
  · intro t
    have ok := transfer (σ:=σ) (x:=x^k) (by rw [pow_right_comm,h,map_pow]) t d
    exact ⟨ok,(aux ok).symm.trans t⟩

theorem one {a b : V} (h : x^n=σ x) (cycle : (σ : G → G)^[6] x=x)
    (d : (C:ℤ) ∣ ev n a) (w : V) (eq : con C=b+mix a w)
    (fix : V) (r : (36:ℤ) • con C=mix a fix) (top : (x^C)^M=1)
    (cp : M.Coprime 6) (k : ℕ) :
    (act σ x a)^k=1 ↔ (x^C)^k=1 := by
  refine ⟨fun e => ?_,fun t => ((two h cycle d w eq k).mpr t).1⟩
  have u (j : ℕ) : (σ : G → G)^[j] (x^k)=((σ : G → G)^[j] x)^k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,map_pow,Function.iterate_succ_apply']
  have v : act σ (x^k) a=1 := by
    rw [evaluate σ (x^k) (n:=n) (by rw [pow_right_comm,h,map_pow])]
    rw [evaluate σ x h,←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast] at e
    exact e
  have f := span σ (x^k) (by rw [u,cycle]) v fix
  rw [←r,scale,con_act,zpow_ofNat,pow_right_comm x k C] at f
  have a₁ := orderOf_dvd_of_pow_eq_one f
  have a₂ := orderOf_dvd_of_pow_eq_one
    (show ((x^C)^k)^M=1 by rw [pow_right_comm,top,one_pow])
  have c : M.Coprime 36 := cp.pow_right 2
  exact orderOf_eq_one_iff.mp ((c.of_dvd_left a₂).eq_one_of_dvd a₁)

theorem roundBound (a : Fin 6 → V) (r : V) (D H : ℤ) (p : 0<D)
    (err : ∀ i, 2*|r i|≤D) (bound : ∀ i j, |a i j|≤H)
    (z : V) (eq : ∀ j, D*z j=∑ i, r i*a i j) (j : Fin 6) : |z j|≤3*H := by
  have g := abs_sum_le_sum_abs (fun i => r i*a i j) univ
  rw [←eq,abs_mul,abs_of_pos p] at g
  have t : ∑ i, 2*|r i*a i j|≤∑ _i : Fin 6, D*H := by
    apply sum_le_sum
    intro i _
    rw [abs_mul,←mul_assoc]
    exact mul_le_mul (err i) (bound i j) (abs_nonneg _) p.le
  rw [←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ p;push_cast at t;linarith

end BitRace.Hex

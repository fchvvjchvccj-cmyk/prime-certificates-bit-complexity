import tools.e3.PowerFrozen

/-! 逐项说明新旧覆盖关系，并对任意长的两类旧反例调用冻结时钟。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem rep_test (g t : ℕ) (lo : 1 ≤ t) (hi : t < Rad) :
    Power.rejects (rep (g+1) (t+1)) ↔ ¬ ((t+1).Prime ∧ ∃ i : ℕ, g+1=(t+1)^i) := by
  rw [← rep_eq,raw_test,test,List.length_replicate]
  by_cases e : t=1
  · subst t
    rw [ite_eq_right (by omega),show List.replicate 1 g = [g] from rfl,
      show raw [g] = 2^(g+1)+1 by simp [raw],pair_iff (by omega)]
    rw [and_iff_right (by decide : (1+1:ℕ).Prime)]
  · rw [ite_eq_left (by omega),show List.replicate t g = g::List.replicate (t-1) g by
      conv => lhs;rw [← Nat.sub_add_cancel lo,List.replicate_succ],head_iff]
    have all : ∀ a ∈ List.replicate (t-1) g, a=g := fun a ha => (List.mem_replicate.mp ha).2
    rw [and_iff_right all,primeFlag,decide_eq_true_eq,possibleGap,show t-1+2=t+1 by omega]

theorem dominates (big : 1 < n) (h : hit n) : Power.rejects n := by
  obtain ⟨gs,rfl,h⟩ := h
  by_cases on : 2 ≤ gs.length ∧ gs.length < Rad
  · have uniform : ∃ g, ∀ a ∈ gs, a=g := by
      rcases h with ⟨g,_,all,_⟩|⟨g,all,_⟩ <;> exact ⟨g,all⟩
    obtain ⟨g,all⟩ := uniform
    have eq : gs = List.replicate gs.length g := by
      clear big on h
      induction gs with
      | nil => rfl
      | cons a l ih =>
        rw [List.length_cons,List.replicate_succ,all a (by simp)]
        exact congrArg _ (ih (fun k hk => all k (by simp [hk])))
    rw [eq,rep_eq,rep_test g gs.length (by omega) on.2]
    rintro ⟨pr,i,e⟩
    rcases h with ⟨a,pos,each,lt⟩|⟨a,each,bad⟩
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil gs (List.length_pos_iff.mp (by omega : 0 < gs.length))
      have ga := (all x hx).symm.trans (each x hx)
      simp [origin,greater] at lt
      cases i with
      | zero => rw [pow_zero] at e;omega
      | succ i =>
        have : gs.length+1 ≤ (gs.length+1)^(i+1) :=
          Nat.le_self_pow (by omega) _
        omega
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil gs (List.length_pos_iff.mp (by omega : 0 < gs.length))
      have ga := (all x hx).symm.trans (each x hx)
      subst a
      apply bad
      simp only [origin,allow,ite_eq_right (by omega : gs.length ≠ 1)]
      exact orbit_ok pr (by omega) e
  · rw [raw_test,test,ite_eq_right on,exact_iff]
    exact h

theorem three (h : ℕ) (pos : 0 < h) :
    Power.rejects (rep h 3) ↔ ¬ ∃ i : ℕ, h=3^i := by
  have e := rep_test (h-1) 2 (by decide) (by decide)
  rwa [Nat.sub_add_cancel pos,and_iff_right (by decide : (2+1:ℕ).Prime)] at e

theorem covers_patch {m : ℕ} (hm : 0 < m) (cp : (m+1).Coprime 6)
    (big : 1 < n) (h : combinedHit m n) : Power.rejects n := by
  rcases h with old|⟨use,g,rfl⟩
  · exact dominates big old
  have dv := ((condition m _).mp use).2.2
  rw [size_two,show g+g+3-1=2*(g+1) by omega] at dv
  rw [show raw [g,g] = rep (g+1) 3 from rep_eq g 2,three _ (by omega)]
  rintro ⟨i,e⟩
  have c2 := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cp
  have c3 := Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cp
  have div := c2.dvd_of_dvd_mul_left dv
  rw [e] at div
  have := (c3.pow_right i).gcd_eq_one
  rw [Nat.gcd_eq_left div] at this
  omega

theorem first_family (k : ℕ) : Power.rejects (triple k) := by
  rw [triple,three _ (by have := room k;omega)]
  rintro ⟨i,e⟩
  have dvd : 19 ∣ 3^i := e ▸ dvd_mul_right 19 _
  exact (by decide : ¬19 ∣ 3) ((by decide : Nat.Prime 19).dvd_of_dvd_pow dvd)

open Beyond

theorem second_family (k : ℕ) (hk : 1 ≤ k) : Power.rejects (number k) := by
  have pos : 0 < Beyond.width k := by have := Beyond.growth k;omega
  rw [number,three _ pos]
  rintro ⟨i,e⟩
  have high : 8 ≤ Beyond.base k := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by decide : 0 < 3) hk : 3^1 ≤ 3^k)
  have big : 3 < coeff k := by nlinarith [Beyond.sum k]
  obtain ⟨j,hj⟩ := (once k).1
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  have a : q ∣ coeff k := hj.symm ▸ dv.trans (dvd_mul_left j 3)
  have div : q ∣ Beyond.width k := a.trans (dvd_mul_left _ _ : coeff k ∣ Beyond.width k)
  rw [e] at div
  have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow div)
  subst q
  apply (once k).2
  rw [hj]
  exact Nat.mul_dvd_mul (dvd_refl 3) dv

theorem fixed_family {J : Tail S} {P : OddPlan (Panel S)} (hP : power_Installed J P)
    (large : 131072 ≤ (number k).size) :
    ∀ z : Bits, (P.plan.tree (number k)).accept z = false ∧
      2048*((P.plan.tree (number k)).time z+1) ≤ (number k).size^2 ∧
      (P.plan.tree (number k)).time z+1 < CM.V (number k).size := by
  have hk : 1 ≤ k := by
    by_contra! low
    rw [Beyond.bits,show k=0 by omega] at large
    exact (by decide : ¬131072 ≤ 2*Beyond.width 0+1) large
  have pos : 0 < Beyond.width k := by have := Beyond.growth k;omega
  obtain ⟨_,_,ok⟩ := power_refuses hP (odd_rep pos) large (second_family k hk)
  exact fun z => ⟨(ok z).1,(ok z).2.2⟩

end BitRace.Replay.Composite.ShapeTest.Power

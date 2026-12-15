import RaceRatioGate

/-! 正号的大余因子版本，以及二次范数的局部非平凡性。 -/
namespace BitRace.Ratio
open BitRace.Fold
variable {n q C s : ℕ}

theorem extended (pq : q.Prime) (oq : Odd q) (big : 1<n)
    (eq : n=1+2*q*C) (lt : C<2*q*(2*q-1))
    (w : ZMod n) (top : w^q=1) (diff : w≠1)
    (empty : ∀ a b : ℕ, 1≤a → 1≤b → C%(2*q)=a+b → C/(2*q)=a*b → False) :
    n.Prime := by
  have sub : 2*q ∣ n-1 := ⟨C,by omega⟩
  have co : q.Coprime n := by
    rw [eq,mul_comm 2 q,mul_assoc]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)).symm
  obtain ⟨r,pr,dv,ne⟩ := visible big pq.pos co top diff
  let : Fact r.Prime := ⟨pr⟩
  let y := ZMod.castHom dv (ZMod r) w
  have ty : y^q=1 := by unfold y;rw [←map_pow,top,map_one]
  have yy : y≠0 := by intro h;rw [h,zero_pow pq.ne_zero] at ty;exact zero_ne_one ty
  have ord : orderOf y=q := by
    rcases pq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one ty) with h|h
    · have a := pow_orderOf_eq_one y
      rw [h,pow_one] at a
      exact (ne a).elim
    exact h
  have rd : q ∣ r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one yy
  have ev : 2 ∣ r-1 := by
    rcases pr.eq_two_or_odd with h|h
    · rw [h] at rd;norm_num at rd
      exact (pq.ne_one rd).elim
    · omega
  have full := (Nat.coprime_two_left.mpr oq).mul_dvd_of_dvd_of_dvd ev rd
  by_contra bad
  obtain ⟨a,b,pa,ab,fac⟩ := product big pr dv bad full sub
  have pp := pq.one_lt
  have e : C=2*q*(a*b)+a+b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*q by omega)
    nlinarith only [eq,fac]
  have h := short (by omega : 1<2*q) pa (by omega : 1≤b) e lt
  exact empty a b pa (by omega) h.1 h.2

theorem pickNorm (big : 1<n) (dv : s ∣ n-1) (pos : 0<s) (odd : Odd s)
    (x : ZMod n) (top : x^s= -1) (diff : x≠ -1) :
    ∃ r : ℕ, r.Prime ∧ ∃ dr : r ∣ n, (ZMod.castHom dr (ZMod r) x)^2 ≠ 1 := by
  obtain ⟨r,pr,d,h⟩ := weakenNorm big dv pos odd x top diff
  refine ⟨r,pr,d,?_⟩
  intro equ
  have t := congrArg (ZMod.castHom d (ZMod r)) top
  rw [map_pow,map_neg,map_one] at t
  obtain ⟨j,hj⟩ := odd
  rw [hj,pow_succ,pow_mul,equ,one_pow,one_mul] at t
  exact h t

theorem splitSign {R : Type} [CommRing R] (x : R) (oq : Odd q)
    (ok : x^q= -1) (diff : x≠ -1) : (-x)^q=1 ∧ -x≠1 :=
  ⟨by rw [oq.neg_pow,ok,neg_neg],fun h => diff (neg_eq_iff_eq_neg.mp h)⟩

theorem entropy {U V : Type} [Fintype U] [Fintype V] (k t : ℕ)
    (code : (Fin k → U) → V × Fin t) (inj : Function.Injective code) :
    Fintype.card U ^ k ≤ Fintype.card V*t := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

end BitRace.Ratio

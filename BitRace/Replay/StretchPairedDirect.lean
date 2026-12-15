import BitRace.Replay.StretchPairedSigned

/-!
Credit: the uniform-pair collaborators in the research project,
main R0007, round 18. This adapts the
additive-order detector and geometric annihilator of
research/uniform/lean/RaceInlineDetect.lean (blob R0008)
and RaceInlineQuotient.lean (blob R0009).
Their RaceInlineDirect.noSquares treats general two-sided list supports.
Here the entire predecessor exponent is n-1. A single nonzero accumulator
already forces primality by the missing quotient of gcd(n-1,p-1), even
when different labels use different bases. No trace lifting is needed.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Direct

open Finset Signed Binary Producer Coupled Intake Bank Divide

variable {n p q : ℕ} {W a t : ZMod n}

/-- One and the same prime works for every factor of W. -/
def Focus (W : ZMod n) (d : p ∣ n) : Prop :=
  ∀ f z : ZMod n, f ∣ W → f*z=0 → ZMod.castHom d (ZMod p) z=0

theorem focus (pos : 0<n) (nonzero : W ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ d : p ∣ n, Focus W d := by
  let : NeZero n := ⟨pos.ne'⟩
  have more : addOrderOf W ≠ 1 := by
    intro e
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf W ∣ 1 by rw [e])
    exact nonzero (by simpa using h)
  obtain ⟨p,pr,h⟩ := Nat.exists_prime_and_dvd more
  have d : p ∣ n := h.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  refine ⟨p,pr,d,?_⟩
  intro f z part ann
  have mz : W*z=0 := by
    obtain ⟨u,e⟩ := part
    rw [e,mul_comm f,mul_assoc,ann,mul_zero]
  rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact h.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,mz]))

theorem geometric {d : p ∣ n} (dq : q ∣ n-1) (top : a^(n-1)=1)
    (bad : (ZMod.castHom d (ZMod p) a)^((n-1)/q)=1) :
    ∃ z : ZMod n, (a^((n-1)/q)-1)*z=0 ∧ ZMod.castHom d (ZMod p) z=(q:ZMod p) := by
  refine ⟨∑ i ∈ range q, (a^((n-1)/q))^i,?_,?_⟩
  · rw [mul_comm,geom_sum_mul,← pow_mul,Nat.div_mul_cancel dq,top,sub_self]
  · simp only [map_sum,map_pow,bad,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem separated (pr : p.Prime) (d : p ∣ n) (dq : q ∣ n-1) (big : 1<n) :
    (q:ZMod p) ≠ 0 := by
  have h : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right big.le).mpr (Nat.coprime_one_right n)
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun e => pr.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd d (e.trans dq))

/-- Vanishing at p lifts to every p-power dividing the original modulus. -/
theorem liftPower (big : 1 < n) (pr : p.Prime) (d : p ∣ n)
    (dq : q ∣ n-1) (top : a^(n-1)=1)
    (bad : (ZMod.castHom d (ZMod p) a)^((n-1)/q)=1)
    {j : ℕ} (support : p^j ∣ n) : p^j ∣ (a^((n-1)/q)-1).val := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨z,ann,e⟩ := geometric dq top bad
  have cop : p.Coprime z.val := by
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    apply separated pr d dq big
    rw [← e,← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
    exact h
  have zero : n ∣ (a^((n-1)/q)-1).val*z.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ann]
  exact (cop.pow_left j).dvd_of_dvd_mul_right (support.trans zero)

theorem visible (big : 1 < n) (pr : p.Prime) {d : p ∣ n} (fixed : Focus W d)
    (dq : q ∣ n-1) (top : a^(n-1)=1) (row : a^((n-1)/q)-1 ∣ W) :
    (ZMod.castHom d (ZMod p) a)^((n-1)/q) ≠ 1 := by
  intro bad
  obtain ⟨z,ann,e⟩ := geometric dq top bad
  exact separated pr d dq big (e.symm.trans (fixed _ z row ann))

/-- A label may choose either seed. The accumulator and p never change. -/
theorem decisive (big : 1<n) (nonzero : W ≠ 0)
    (rows : ∀ q ∈ (n-1).primeFactors,
      ∃ u : ZMod n, u^(n-1)=1 ∧ u^((n-1)/q)-1 ∣ W) : n.Prime := by
  obtain ⟨p,pr,d,fixed⟩ := focus (by omega) nonzero
  let : Fact p.Prime := ⟨pr⟩
  by_contra composite
  have strict : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d)
    (fun e => composite (e ▸ pr))
  have pos := pr.one_lt
  let g := Nat.gcd (n-1) (p-1)
  have gl : g ∣ n-1 := Nat.gcd_dvd_left _ _
  have gr : g ∣ p-1 := Nat.gcd_dvd_right _ _
  have ratio : g*((n-1)/g)=n-1 := Nat.mul_div_cancel' gl
  have ne : (n-1)/g ≠ 1 := by
    intro e
    rw [e,mul_one] at ratio
    have := Nat.le_of_dvd (by omega : 0 < p-1) gr
    omega
  obtain ⟨q,prime,b⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨w,hw⟩ := b
  have eq : n-1=q*(g*w) := by rw [← ratio,hw]; ring
  have dq : q ∣ n-1 := ⟨_,eq⟩
  have short : g ∣ (n-1)/q := ⟨w,by rw [eq,Nat.mul_div_cancel_left _ prime.pos]⟩
  obtain ⟨u,top,row⟩ := rows q (prime.mem_primeFactors dq (by omega))
  apply visible big pr fixed dq top row
  let x := ZMod.castHom d (ZMod p) u
  have hx : x^(n-1)=1 := by unfold x; rw [← map_pow,top,map_one]
  have good : x ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : n-1 ≠ 0)] at hx
    exact zero_ne_one hx
  have order : orderOf x ∣ g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (ZMod.orderOf_dvd_card_sub_one good)
  exact orderOf_dvd_iff_pow_eq_one.mp (order.trans short)

theorem shortcut (big : 1<n) (odd : Odd n) (x : a^((n-1)/2)= -1)
    (y : D t ((n+1)/2)= -2) (ne : product a t ≠ 0) : n.Prime := by
  have nz := (simplifyProduct big odd x y 1).mpr (by rwa [pow_one])
  rw [pow_one] at nz
  refine decisive big nz ?_
  intro q h
  refine ⟨a,?_,?_⟩
  · rw [← topPower odd,x]
    ring
  · exact dvd_prod_of_mem (tag (n-1) (n+1) a t)
      (show Sum.inl q ∈ labels (n-1) (n+1) from inl_mem_disjSum.mpr h)

def directHalf (n i j : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n % 2=1 ∧ v.1^i= -1 ∧ fastD v.2 j= -2 ∧ product v.1 v.2 ≠ 0)

theorem equivalent (n : ℕ) (v : ZMod n × ZMod n) :
    directHalf n ((n-1)/2) ((n+1)/2) v = fastVerify n v := by
  rw [← Signed.equivalent,Bool.eq_iff_iff,directHalf,half,decide_eq_true_eq,
    decide_eq_true_eq,fastDEq]
  constructor
  · rintro ⟨big,h,x,y,nz⟩
    have hp := shortcut big (Nat.odd_iff.mpr h) x y nz
    let : Fact n.Prime := ⟨hp⟩
    exact ⟨big,h,x,y,pow_ne_zero _ nz⟩
  · rintro ⟨big,h,x,y,nz⟩
    exact ⟨big,h,x,y,fun e => nz (by rw [e,zero_pow (Nat.two_pow_pos _).ne'])⟩

def directCheck (n i j : ℕ) (v : ZMod n × ZMod n) :=
  unitGate v.1 v.2 && directHalf n i j (fastProduce (n-1) (n+1) (dual v))

theorem sameCheck (n : ℕ) (v : ZMod n × ZMod n) :
    directCheck n ((n-1)/2) ((n+1)/2) v = check n v := by
  rw [directCheck,equivalent]
  rfl

theorem fromCut {z : Bits} {s : Debt} {r : Flow 0} {out : List Cell}
    (big : 1296 ≤ n) (g : Cut n z s r out) :
    directCheck n (digits Cell.ds out) (digits Cell.du out)
      (digits Cell.s out,digits Cell.u out) = test n z := by
  have l : (n-1)/2=digits Cell.ds out := g.small.1
  have h : (n+1)/2=digits Cell.du out := g.large.1
  have u : digits Cell.s out=(parts z).1 % n := congrArg Prod.fst g.coords
  have v : digits Cell.u out=(parts z).2 % n := congrArg Prod.snd g.coords
  rw [← l,← h,sameCheck,u,v,ZMod.natCast_mod,ZMod.natCast_mod,test,ite_eq_right (not_lt.mpr big)]

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Direct

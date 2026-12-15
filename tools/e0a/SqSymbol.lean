import SqOdd
namespace BitRace.Sq
variable {k : ℕ}
theorem parity (hk : 3≤k) (dk : 4 ∣ k) (i : ℕ) (oi : Odd i) : U k i%4=i%4 := by
  obtain ⟨n,rfl⟩ := oi
  induction n with
  | zero => rfl
  | succ n ih =>
    have v := zeroK (su hk) dk (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+2 by omega]
    omega

theorem stepJ (hk : 3≤k) (b n : ℕ) :
    U k (n+2*b) ≡ U k n [MOD U k b] := by
  let R := ZMod (U k b)
  have zero : (U k b:R)=0 := ZMod.natCast_self _
  have st (i : ℕ) : (U k (i+2):R)+U k i=k*(U k (i+1):R) := by
    simpa using congrArg (fun z : ℕ => (z:R)) ((su hk).rule i)
  have first : (U k (2*b):R)=0 := by rw [(twice hk _).1,Nat.cast_mul,zero,mul_zero]
  have second : (U k (1+2*b):R)=1 := by
    cases b with
    | zero => simp [U,L]
    | succ b =>
      have p := congrArg (fun z : ℕ => (z:R)) (shift hk (su hk) 1 b)
      push_cast at p
      rw [add_comm 1 b,zero,show U k 1=1 from rfl,Nat.cast_one,mul_zero] at p
      have v := st (1+2*b)
      rw [show 1+2*b+1=2*(b+1) by omega,first,mul_zero] at v
      rw [show 1+2*(b+1)=1+2*b+2 by omega]
      linear_combination v-p
  rw [←ZMod.natCast_eq_natCast_iff]
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_add,first,show U k 0=0 from rfl,Nat.cast_zero]
  | one => rw [second,show U k 1=1 from rfl,Nat.cast_one]
  | more n ih jh =>
    rw [show n+2+2*b=n+2*b+2 by omega]
    have p := st (n+2*b)
    rw [ih,show n+2*b+1=n+1+2*b by omega,jh] at p
    exact add_right_cancel (p.trans (st n).symm)

theorem jac (hk : 3≤k) (dk : 4 ∣ k) (a b : ℕ) (oa : Odd a) (ob : Odd b) :
    jacobiSym (U k a) (U k b)=jacobiSym a b := by
  have pa := parity hk dk a oa
  have pb := parity hk dk b ob
  have ha := Nat.odd_iff.mp oa
  have hb := Nat.odd_iff.mp ob
  have ua : Odd (U k a) := Nat.odd_iff.mpr (by omega)
  have ub : Odd (U k b) := Nat.odd_iff.mpr (by omega)
  by_cases lt : a < b
  · rw [jacobiSym.quadratic_reciprocity ua ub,jacobiSym.quadratic_reciprocity oa ob,jac hk dk b a ob oa]
    have p : (-1:ℤ)^(U k a/2 * (U k b/2))=(-1:ℤ)^(a/2*(b/2)) := by
      rw [←pow_mod_orderOf,←pow_mod_orderOf (-1:ℤ) (a/2*(b/2)),orderOf_neg_one]
      norm_num
      rw [Nat.mul_mod,Nat.mul_mod (a/2),show U k a/2%2=a/2%2 by omega,show U k b/2%2=b/2%2 by omega]
    rw [p]
  by_cases eq : a=b
  · subst a
    by_cases j : b=1
    · subst b;simp [U,L]
    have pos : 1 < U k b := (inc hk (by decide : 0<1) 1).trans_le
      ((strictMono_nat_of_lt_succ (inc hk (by decide : 0<1))).monotone (show 2≤b by omega))
    rw [jacobiSym.mod_left,Int.emod_self,jacobiSym.mod_left (b:ℤ),Int.emod_self]
    rw [jacobiSym.zero_left pos,jacobiSym.zero_left (by omega)]
  by_cases l : 2*b≤a
  · let r := a-2*b
    have t : r+2*b=a := by unfold r;omega
    have v := stepJ hk b r
    rw [t] at v
    have y : (U k a:ℤ) % U k b=(U k r:ℤ)%U k b := by exact_mod_cast (show U k a%U k b=U k r%U k b from v)
    rw [jacobiSym.mod_left' y,jac hk dk r b (Nat.odd_iff.mpr (by omega)) ob]
    apply jacobiSym.mod_left'
    rw [←t,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.add_mul_emod_self_right]
  let r := 2*b-a
  have t : r+a=2*b := by unfold r;omega
  have v : U k b ∣ U k a+U k r := by
    have u := shift hk (su hk) r (a-b)
    rw [show r+2*(a-b)=a by omega,show r+(a-b)=b by omega] at u
    rw [u];simp
  have neg (x y z : ℕ) (h : z ∣ x+y) :
      (x:ℤ)%z=(-(y:ℤ))%z := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(y:ℤ)-x= -↑(x+y) by push_cast;ring]
    exact dvd_neg.mpr (by exact_mod_cast h)
  have q : b ∣ a+r := by rw [add_comm,t];simp
  have ch : (U k b:ZMod 4)=(b:ZMod 4) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr pb
  rw [jacobiSym.mod_left' (neg _ _ _ v),jacobiSym.neg _ ub,jac hk dk r b (Nat.odd_iff.mpr (by omega)) ob,
    jacobiSym.mod_left' (neg _ _ _ q),jacobiSym.neg _ ob]
  simp [ch]
termination_by (a+b,b)
decreasing_by all_goals omega
end BitRace.Sq

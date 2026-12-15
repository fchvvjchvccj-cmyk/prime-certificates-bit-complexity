import BitRace.Replay.StretchPairedDirect

/-!
Short remainder variant of the interval-order gate from the uniform
collaborators in the research project, main 7262456.
The common prime comes from EF31. Its local gcd E sees all labels
at once. A new short difference covers the first sum window and
only the later windows need a bound. A separate bounded-shape
exit does not need a last power at all. The geometric sum in EF31
is an argument about soundness, not a loop of the verifier.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Interval

open Direct

variable {A C R T J n p f E i j k c s : ℕ} {W x : ZMod n}

def Rows (A : ℕ) (W : ZMod n) :=
  ∀ q ∈ A.primeFactors, ∃ x : ZMod n, x^(n-1)=1 ∧ x^((n-1)/q)-1 ∣ W

theorem localOrder (big : 1<n) (pr : p.Prime) (d : p ∣ n)
    (top : x^(n-1)=1) :
    orderOf (ZMod.castHom d (ZMod p) x) ∣ Nat.gcd (n-1) (p-1) := by
  let : Fact p.Prime := ⟨pr⟩
  let z := ZMod.castHom d (ZMod p) x
  have h : z^(n-1)=1 := by unfold z; rw [← map_pow,top,map_one]
  have nonzero : z ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : n-1 ≠ 0)] at h
    exact zero_ne_one h
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
    (ZMod.orderOf_dvd_card_sub_one nonzero)

/-- Every q in A removes all copies of q from the complementary
index, even when A and C are not coprime. -/
theorem block (big : 1<n) (pr : p.Prime) {d : p ∣ n} (fixed : Focus W d)
    (eq : n-1=A*C) (rows : Rows A W) : A ∣ Nat.gcd (n-1) (p-1) := by
  let e := Nat.gcd (n-1) (p-1)
  obtain ⟨r,hr⟩ : e ∣ n-1 := Nat.gcd_dvd_left _ _
  have pos : 0<A := Nat.pos_of_mul_pos_right (b:=C) (by omega)
  have ac : A ∣ n-1 := ⟨C,eq⟩
  have cop : A.Coprime r := by
    apply Nat.coprime_of_dvd
    intro q pq qa qr
    obtain ⟨x,top,row⟩ := rows q (pq.mem_primeFactors qa pos.ne')
    obtain ⟨u,hu⟩ := qr
    have miss : e ∣ (n-1)/q := by
      have h : n-1=q*(e*u) := by rw [hr,hu]; ring
      exact ⟨u,by rw [h,Nat.mul_div_cancel_left _ pq.pos]⟩
    exact visible big pr fixed (qa.trans ac) top row
      (orderOf_dvd_iff_pow_eq_one.mp ((localOrder big pr d top).trans miss))
  exact cop.dvd_of_dvd_mul_right (show A ∣ e*r by rw [← hr]; exact ac)

theorem delta (decomp : C=R+A*T) :
    (x^C)^J-(x^R)^J = (x^R)^J * (x^(A*T*J)-1) := by
  rw [decomp,pow_add,mul_pow,pow_mul x (A*T) J]
  ring

theorem unitScale (big : 1<n) (top : x^(n-1)=1) :
    IsUnit ((x^R)^J) :=
  ((IsUnit.of_pow_eq_one top (by omega : n-1 ≠ 0)).pow R).pow J

/-- Apply the geometric argument to a fresh base at exponent N.
It is not necessary for the shortened exponent to divide N. -/
theorem escape (big : 1<n) (pr : p.Prime) {d : p ∣ n} (fixed : Focus W d)
    (decomp : C=R+A*T) (top : x^(n-1)=1) (extra : (x^C)^J-(x^R)^J ∣ W) :
    ¬ Nat.gcd (n-1) (p-1) ∣ A*T*J := by
  intro h
  let z := x^(A*T*J)
  have full : z^(n-1)=1 := by
    unfold z
    rw [← pow_mul,Nat.mul_comm (A*T*J) (n-1),pow_mul,top,one_pow]
  have cut : z^((n-1)/(n-1))-1 ∣ W := by
    rw [Nat.div_self (by omega : 0<n-1),pow_one]
    rw [delta decomp] at extra
    exact (dvd_mul_left (z-1) ((x^R)^J)).trans extra
  apply visible big pr fixed (dvd_refl (n-1)) full cut
  rw [Nat.div_self (by omega : 0<n-1),pow_one]
  unfold z
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp ((localOrder big pr d top).trans h)

theorem window (r : R ≤ A) (hi : 0 < i) (hj : 0 < j)
    (e : R+A*T=i+j+A*(i*j)) :
    ∃ k, i*j+k=T ∧ i+j=R+A*k := by
  have less : i*j ≤ T := by
    by_contra! h
    have large := Nat.mul_le_mul_left A (show T+1 ≤ i*j by omega)
    rw [Nat.mul_succ] at large
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le less
  rw [hk,Nat.mul_add] at e
  exact ⟨k,hk.symm,by omega⟩

/-- A proper factor and its complement necessarily solve a common
integer window. The two quotients may share arbitrary factors. -/
theorem pair (big : 1<n) (mid : 1<p) (small : p<n) (d : p ∣ n)
    (eq : n-1=A*C) (decomp : C=R+A*T) (r : R ≤ A)
    (hit : A ∣ Nat.gcd (n-1) (p-1)) :
    ∃ f i j k, Nat.gcd (n-1) (p-1)=A*f ∧ 0<f ∧
      0 < i ∧ 0 < j ∧ f ∣ i ∧ f ∣ j ∧ 1+A*i ∣ n ∧ 1+A*j ∣ n ∧
      i*j+k=T ∧ i+j=R+A*k := by
  let e := Nat.gcd (n-1) (p-1)
  obtain ⟨f,ef⟩ := hit
  have a : 0<A := Nat.pos_of_mul_pos_right (b:=C) (by omega)
  have pf : 0<f := by
    have pos : 0<Nat.gcd (n-1) (p-1) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    by_contra! h
    rw [ef,show f=0 by omega,Nat.mul_zero] at pos
    omega
  obtain ⟨u,pu⟩ : e ∣ p-1 := Nat.gcd_dvd_right _ _
  have pi : p=1+A*(f*u) := by
    change p-1=Nat.gcd (n-1) (p-1)*u at pu
    rw [ef,Nat.mul_assoc] at pu
    omega
  obtain ⟨v,pv⟩ := d
  have hi : 1<v := by
    by_contra! h
    have t := Nat.mul_le_mul_left p h
    rw [Nat.mul_one] at t
    omega
  have ev : e ∣ v-1 := by
    have sum : n-1=(p-1)*v+(v-1) := by
      have h := congrArg (fun k : ℕ => k*v) (Nat.sub_add_cancel mid.le)
      change (p-1+1)*v=p*v at h
      rw [Nat.add_mul,Nat.one_mul] at h
      omega
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (n-1) (p-1)) v)).mpr
    rw [← sum]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨w,vw⟩ := ev
  have vj : v=1+A*(f*w) := by
    change v-1=Nat.gcd (n-1) (p-1)*w at vw
    rw [ef,Nat.mul_assoc] at vw
    omega
  let i := f*u
  let j := f*w
  have ip : 0 < i := by
    by_contra! h
    change p=1+A*i at pi
    rw [show i=0 by omega,Nat.mul_zero] at pi
    omega
  have jp : 0 < j := by
    by_contra! h
    change v=1+A*j at vj
    rw [show j=0 by omega,Nat.mul_zero] at vj
    omega
  have money : R+A*T=i+j+A*(i*j) := by
    apply Nat.mul_left_cancel a
    rw [← decomp,← eq]
    have formula : n=1+A*(i+j+A*(i*j)) := by
      calc
        n=(1+A*i)*(1+A*j) := by rw [pv,pi,vj]
        _=1+A*(i+j+A*(i*j)) := by ring
    omega
  obtain ⟨k,prod,add⟩ := window r ip jp money
  exact ⟨f,i,j,k,ef,pf,ip,jp,dvd_mul_right _ _,dvd_mul_right _ _,
    ⟨v,by rw [pv,pi]⟩,⟨p,by rw [pv,vj,Nat.mul_comm p]⟩,prod,add⟩

theorem first (di : f ∣ i) (dj : f ∣ j) (prod : i*j+0=T) : f^2 ∣ T := by
  rw [← prod,Nat.add_zero,sq]
  exact Nat.mul_dvd_mul di dj

theorem later (di : f ∣ i) (dj : f ∣ j) (hi : 0 < i) (hj : 0 < j)
    (more : 0<k) (prod : i*j+k=T) (add : i+j=R+A*k) :
    (R+A)*f ≤ 2*(T-1) := by
  have low : R+A ≤ i+j := by have t := Nat.le_mul_of_pos_right A more; omega
  have left := Nat.mul_le_mul_left i (Nat.le_of_dvd hj dj)
  have right := Nat.mul_le_mul_left j (Nat.le_of_dvd hi di)
  rw [Nat.mul_comm j i] at right
  have le := Nat.mul_le_mul_right f low
  rw [Nat.add_mul i j f] at le
  omega

theorem safe (big : 1<n) (eq : n-1=A*C) (decomp : C=R+A*T) (r : R ≤ A)
    (cover : ∀ f : ℕ, 0<f → (R+A)*f ≤ 2*(T-1) → f ∣ J)
    (nonzero : W ≠ 0) (rows : Rows A W) (top : x^(n-1)=1)
    (extra : (x^C)^J-(x^R)^J ∣ W) : n.Prime := by
  obtain ⟨p,pr,d,fixed⟩ := focus (by omega) nonzero
  by_contra wrong
  have small : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d)
    (fun h => wrong (h ▸ pr))
  obtain ⟨f,i,j,k,ef,pf,hi,hj,di,dj,_,_,prod,add⟩ :=
    pair big pr.one_lt small d eq decomp r (block big pr fixed eq rows)
  apply escape big pr fixed decomp top extra
  rw [ef,mul_assoc A T J]
  apply Nat.mul_dvd_mul_left
  by_cases h : k=0
  · subst k
    have t := (dvd_mul_right f f).trans (show f*f ∣ T by rw [← sq];exact first di dj prod)
    exact dvd_mul_of_dvd_left t J
  exact dvd_mul_of_dvd_right (cover f pf (later di dj hi hj (by omega) prod add)) T

theorem short (hi : 0 < i) (hj : 0 < j) (prod : i*j+k=T) (add : i+j=R+A*k)
    (tiny : R ≤ c) (limit : T ≤ A*c) : i ≤ 2*c ∨ j ≤ 2*c := by
  by_cases zero : k=0
  · rw [zero,Nat.mul_zero] at add
    omega
  by_contra! bad
  have low : A ≤ i+j := (Nat.le_mul_of_pos_right A (by omega : 0<k)).trans
    (by omega : A*k ≤ i+j)
  have pos := Nat.mul_pos hi hj
  have pa : 0<A := Nat.pos_of_mul_pos_right (b:=c) (by omega)
  have h := Nat.mul_le_mul_right (2*c+1) low
  rw [Nat.add_mul] at h
  have x := Nat.mul_le_mul_left i (show 2*c+1 ≤ j by omega)
  have y := Nat.mul_le_mul_left j (show 2*c+1 ≤ i by omega)
  rw [Nat.mul_comm j i] at y
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm A 2 c] at h
  omega

theorem early (big : 1<n) (eq : n-1=A*C) (decomp : C=R+A*T) (r : R ≤ A)
    (nonzero : W ≠ 0) (rows : Rows A W)
    (tiny : R ≤ c) (limit : T ≤ A*c) (test : ∀ s : ℕ, 0<s → s ≤ 2*c → ¬1+A*s ∣ n) :
    n.Prime := by
  obtain ⟨p,pr,d,fixed⟩ := focus (by omega) nonzero
  by_contra wrong
  have small : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d)
    (fun h => wrong (h ▸ pr))
  obtain ⟨_,i,j,_,_,_,hi,hj,_,_,left,right,prod,add⟩ :=
    pair big pr.one_lt small d eq decomp r (block big pr fixed eq rows)
  rcases short hi hj prod add tiny limit with a|b
  · exact test _ hi a left
  exact test _ hj b right

theorem cheap (big : 1<n) (eq : n-1=A*C) (decomp : C=R+A*T) :
    1+A*s ∣ n ↔ (s^2+T) % (1+A*s) = (s*R) % (1+A*s) := by
  let m := 1+A*s
  have mark : (1:ZMod m) + (A:ZMod m)*(s:ZMod m)=0 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using
      (ZMod.natCast_self (1+A*s))
  have same : (n:ZMod m)=1+(A:ZMod m)*((R:ZMod m)+(A:ZMod m)*(T:ZMod m)) := by
    have h : n=1+A*(R+A*T) := by rw [← decomp];omega
    rw [h,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_natCast_iff']
  change (n:ZMod m)=0 ↔ ((↑(s^2+T):ZMod m)=↑(s*R))
  rw [same,Nat.cast_add,Nat.cast_pow,Nat.cast_mul]
  constructor
  · intro h
    linear_combination (s:ZMod m)^2*h - ((s:ZMod m)*(R:ZMod m)+(T:ZMod m)*((A:ZMod m)*(s:ZMod m)-1))*mark
  intro h
  linear_combination (A:ZMod m)^2*h + (1-(A:ZMod m)*(s:ZMod m)+(A:ZMod m)*(R:ZMod m))*mark

theorem missingFirst : (45:ℕ)=5*9 ∧ (8:ℕ)^44 % 45=1 ∧
    (8:ℕ)^22 % 45 ≠ 1 ∧ (8:ℕ)^8 % 45=1 := by decide

theorem missingLater : (49:ℕ)=7*7 ∧ (19:ℕ)^48 % 49=1 ∧
    (19:ℕ)^16 % 49 ≠ 1 ∧ (19:ℕ)^15 % 49 ≠ 1 ∧ (19:ℕ)^30 % 49=1 := by decide

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Interval

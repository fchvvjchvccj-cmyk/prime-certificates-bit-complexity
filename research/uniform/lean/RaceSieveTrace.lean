import RaceSieve
import RaceSquareMinus
import RaceBridgeSigned

/-! 投影值可以来自任意字符串。先取共同素因子，再对该处的根定向。 -/
namespace BitRace.Sieve
open BitRace.Hidden BitRace.Square
variable {n P A C H : ℕ}

theorem traceOrder (big : 1<n) (odd : Odd n) (take : P ∣ n+1)
    (x : ZMod n) (top : D x P=2) (L : List ℕ) (valid : ∀ j ∈ L, j ∣ P)
    (ne : (L.map (fun j => D x j-2)).prod ≠ 0) :
    ∃ p E : ℕ, p.Prime ∧ p ∣ n ∧ E ∣ P ∧ (E ∣ p-1 ∨ E ∣ p+1) ∧ ∀ j ∈ L, ¬E ∣ j := by
  let : NeZero n := ⟨by omega⟩
  let good (j p : ℕ) := ∀ dv : p ∣ n, D (ZMod.castHom dv (ZMod p) x) j ≠ 2
  have step (j : ℕ) (hj : j ∈ L) (p : ℕ) (pr : p.Prime) (dv : p ∣ n)
      (no : ¬good j p) : ∃ t : ZMod n, (D x j-2)*t=0 ∧ ZMod.castHom dv (ZMod p) t≠0 := by
    unfold good at no
    push Not at no
    obtain ⟨_,h⟩ := no
    obtain ⟨k,e⟩ := valid j hj
    let : Fact p.Prime := ⟨pr⟩
    let f := ZMod.castHom dv (ZMod p)
    have two : f (D x j)=2 := ((mapTrace f _ _).1).trans h
    refine ⟨slope (D x j) k,by rw [slope_eq,compose,←e,top,sub_self],?_⟩
    rw [slope_at f _ two]
    apply pow_ne_zero
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro y
    exact pr.not_dvd_one ((Nat.dvd_add_right dv).mp
      (y.trans ((dvd_mul_left k j).trans (e ▸ take))))
  obtain ⟨p,pr,dv,ok⟩ := Duo.support L _ good step ne
  let : Fact p.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom dv (ZMod p)
  let g := algebraMap (ZMod p) K
  let T := g (f x)
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => odd.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h) ▸ dv)
  obtain ⟨d,r⟩ := IsAlgClosed.exists_pow_nat_eq (T^2-4) (by decide : 0<2)
  let z := (T+d)/2
  let v := (T-d)/2
  have add : z+v=T := by unfold z v;field_simp;ring
  have unit : z*v=1 := by unfold z v;field_simp;linear_combination -r
  have stable : (z+v)^p=z+v := by rw [add];unfold T;rw [←map_pow,ZMod.pow_card]
  have test (j : ℕ) : D (f x) j=2 ↔ orderOf z ∣ j := by
    rw [orderOf_dvd_iff_pow_eq_one,← (show Function.Injective g from g.injective).eq_iff,
      (mapTrace g _ _).1,map_ofNat,←show z+v=g (f x) from add,traceD unit]
    have e : z^j*v^j=1 := by rw [←mul_pow,unit,one_pow]
    constructor
    · intro h
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination z^j*h-e
    · intro h;rw [h,one_mul] at e;rw [h,e];ring
  exact ⟨p,_,pr,dv,(test P).mp (by rw [←(mapTrace f _ _).1,top,map_ofNat]),
    sign unit stable,fun j hj h => ok j hj dv ((test j).mpr h)⟩

theorem signedEnd {a R T W Q U e : ℤ} (big : 1<n) (odd : Odd n)
    (s : Bridge.Scale a R T W) (near : Bridge.Near a R W Q U e)
    (eq : (n:ℤ)+1=a*(R+a*T)) (cast : a=(P:ℤ)) (take : P ∣ n+1)
    (x : ZMod n) (top : D x P=2) (L : List ℕ) (valid : ∀ j ∈ L, j ∣ P)
    (ne : (L.map (fun j => D x j-2)).prod ≠ 0)
    (full : ∀ E : ℕ, E ∣ P → (∀ j ∈ L, ¬E ∣ j) → P ∣ E) :
    n.Prime ↔ ¬Bridge.Hit a R T W Q U e := by
  obtain ⟨p,E,pr,dv,ep,dir,miss⟩ := traceOrder big odd take x top L valid ne
  apply Bridge.prime_iff s near eq big
  refine ⟨p,pr,dv,?_⟩
  rw [cast]
  rcases dir with h|h
  · left
    have t := Int.natCast_dvd_natCast.mpr ((full E ep miss).trans h)
    rwa [Nat.cast_sub pr.one_lt.le,Nat.cast_one] at t
  right
  exact_mod_cast (full E ep miss).trans h

theorem certificate {k : ℕ} (big : 1<n) (odd : Odd n) (pa : 0<A)
    (sn : n=A*C+1) (ak : A=2^(k+1)) (w : ZMod n) (neg : w^(2^k)= -1)
    (take : P ∣ n+1) (x : ZMod n) (top : D x P=2)
    (S : Finset ℕ) (full : ∀ d, Box A C H d → d ∈ S)
    (ne : D x (cross A P H S)≠2) : n.Prime := by
  let J := cross A P H S
  obtain ⟨p,E,pr,dv,ep,dir,miss⟩ := traceOrder big odd take x top [J]
    (by simp only [List.mem_singleton];rintro _ rfl;exact Nat.gcd_dvd_left ..)
    (by simpa [J,sub_ne_zero] using ne)
  have lane : p ≡ 1 [MOD E] ∨ p ≡ n [MOD E] := by
    rcases dir with h|h
    · exact Or.inl ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr h).symm
    exact Or.inr (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr (ep.trans take)).symm))
  have q := Nat.modEq_zero_iff_dvd.mpr (ep.trans take)
  have qn := q.mul_right n
  rw [add_mul,one_mul,zero_mul,←sq] at qn
  have per : n^2 ≡ 1 [MOD E] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl n) (qn.trans (by rw [add_comm 1];exact q.symm))
  by_contra bad
  obtain ⟨u,v,hu,hv,mul,du,dv'⟩ := Duo.orient big pr dv lane per bad
  have aux (y : ℕ) (hy : 1<y) (yy : y ∣ n) : ∃ t : ℕ, 0 < t ∧ y=A*t+1 := by
    have z : y ≡ 1 [MOD A] := ak.symm ▸ Thirteen.auxiliary odd w neg y yy
    obtain ⟨t,h⟩ := (Nat.modEq_iff_dvd' hy.le).mp z.symm
    exact ⟨t, Nat.pos_of_mul_pos_left (h ▸ (by omega : 0<y-1) : 0<A*t),by omega⟩
  obtain ⟨i,pi,ui⟩ := aux u hu ⟨v,mul⟩
  obtain ⟨j,pj,vj⟩ := aux v hv ⟨u,mul.trans (mul_comm ..)⟩
  have ci : C=A*(i*j)+j+i := by
    apply Nat.eq_of_mul_eq_mul_left pa
    rw [ui,vj,sn] at mul
    nlinarith only [mul]
  have ei := (Nat.modEq_iff_dvd' hu.le).mp du.symm
  have ej := Nat.modEq_zero_iff_dvd.mp ((dv'.add_right 1).trans q)
  rw [ui,Nat.add_sub_cancel] at ei
  rw [vj,add_assoc] at ej
  exact miss J List.mem_cons_self (opposite pi pj ep ci (.inl ⟨ei,ej⟩) S full)

#print axioms certificate
#print axioms signedEnd
#print axioms missing
#print axioms splitKey
end BitRace.Sieve

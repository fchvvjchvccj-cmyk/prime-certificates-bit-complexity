import RaceTwistSeven

/-! 每个素因子分别下降。只要求奇数和排除特征七，特征三由见证自动排除。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open PlusTrace
variable {R : Type} [CommRing R]
open Credit Quartic
variable {n p j : ℕ}

theorem allFactors (odd : n%2=1) (h7 : p≠7) (z : ZMod n)
    (v : check z j=0) (hp : p.Prime) (d : p ∣ n) :
    3 ∣ p-1 ∧ (7^(j+1) ∣ p-1 ∨ 7^(j+1) ∣ p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom d (ZMod p)
  have gt := oddPrime odd hp d
  have nt : (2:ZMod p)≠0 := by
    rw [←Nat.cast_ofNat (R:=ZMod p) (n:=2),Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have eq : -3*(f (aux z (j+1)))^2=4 := by
    have h := telescope z (j+1)
    rw [top v] at h
    rw [←map_pow,←show f (-3)= -3 by rw [map_neg,map_ofNat],←map_mul,←h]
    rw [map_add,map_ofNat];ring
  have three : (3:ZMod p)≠0 := by
    intro he
    apply pow_ne_zero 2 nt
    rw [show (2:ZMod p)^2=4 by ring,←eq,he,neg_zero,zero_mul]
  obtain ⟨w,_,hw⟩ := recover _ eq (isUnit_iff_ne_zero.mpr nt)
  constructor
  · have w3 : w^3=1 := by linear_combination (w-1)*hw
    have nw : w≠0 := by intro e;rw [e] at hw;norm_num at hw
    have ne : w≠1 := by intro e;rw [e] at hw;apply three;linear_combination hw
    have wo : orderOf w=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_of_pow_eq_one w3)).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
    rw [←wo]
    exact ZMod.orderOf_dvd_card_sub_one nw
  let L := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) L).comp f
  have h₂ : (2:L)≠0 := by
    rw [←Nat.cast_ofNat (R:=L) (n:=2),Ne,CharP.cast_eq_zero_iff L p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have h₇ : (7:L)≠0 := by
    rw [←Nat.cast_ofNat (R:=L) (n:=7),Ne,CharP.cast_eq_zero_iff L p]
    exact fun e => h7 (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp e).resolve_left hp.ne_one)
  let a := g (seed z)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-4) (by decide : 0<2)
  let x := (a+r)/2
  let y := (a-r)/2
  have prod : x*y=1 := by unfold x y;field_simp;linear_combination -hr
  have sum : x+y=a := by unfold x y;field_simp;ring
  have hc := congrArg g v
  simp only [check,cubic,V,map_sub,map_add,map_pow,map_mul,map_one,map_ofNat,map_zero,
    (pair_map g _ _).1] at hc
  have e : cubic (pair (x+y) (7^j)).1=0 := by rw [sum];exact hc
  have ord := Tower.primitive prod h₇ e
  have hh : x^p+y^p=x+y := by
    rw [←add_pow_char,sum]
    simp [a,g,f,←map_pow,ZMod.pow_card]
  rw [←ord]
  exact Tower.fixedSign prod hp.pos hh

theorem lift (two : 2≤n) (odd : n%2=1) (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1)
    (z : ZMod n) (v : check z j=0) : Aligned n 6 (7^(j+1)) := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  exact evenStep odd ⟨by decide,f,p,hp,d,allFactors odd (by
    have := (dvd_pow_self 7 (Nat.succ_ne_zero j)).trans h
    intro e;rw [e] at d;omega) z v hp d⟩ (by decide)


end BitRace.OrbitEnd.Joint.SumGate.Twist

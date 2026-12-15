import RaceSumDescend
import RaceSumCover

/-! 任意 j，一个标量的范数零同余同时得到 3 和 7^(j+1) 的限制。
    合数时无需不同素因子使用相同共轭分支。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}
namespace Tower
variable {p j : ℕ} {K : Type} [Field K]

theorem descend [Fact p.Prime] [CharP K p] [IsAlgClosed K] (hp : 2<p)
    (h3 : p≠3) (h7 : p≠7) (z w : K) (hz : z^p=z) (hw : w^2+w+1=0)
    (hc : cubic (pair (w*z) (7^j)).1=0) :
    3 ∣ p-1 ∧ (7^(j+1) ∣ p-1 ∨ 7^(j+1) ∣ p+1) := by
  have prime : p.Prime := Fact.out
  have non (k : ℕ) (hk : k.Prime) (ne : p≠k) : (k:K)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    intro h
    exact ne (((Nat.dvd_prime hk).mp h).resolve_left prime.ne_one)
  have h₂ : (2:K)≠0 := by simpa using non 2 (by decide) (by omega)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((w*z)^2-4) (by decide : 0<2)
  let x := (w*z+r)/2
  let y := (w*z-r)/2
  have prod : x*y=1 := by unfold x y;field_simp;linear_combination -hr
  have sum : x+y=w*z := by unfold x y;field_simp;ring
  rw [←sum] at hc
  have ord := primitive prod (by simpa using non 7 (by decide) h7) hc
  have w3 : w^3=1 := by linear_combination (w-1)*hw
  have dv : 3 ∣ p^2-1 := by
    have h : p%3=1 ∨ p%3=2 := by
      have ne : ¬ 3 ∣ p := fun d => h3 (((Nat.dvd_prime prime).mp d).resolve_left (by decide)).symm
      omega
    have ex : p=3*(p/3)+1 ∨ p=3*(p/3)+2 := by omega
    rcases ex with e|e
    · exact ⟨3*(p/3)^2+2*(p/3),Nat.sub_eq_of_eq_add (by
        conv_lhs => rw [e]
        ring)⟩
    · exact ⟨3*(p/3)^2+4*(p/3)+1,Nat.sub_eq_of_eq_add (by
        conv_lhs => rw [e]
        ring)⟩
  have wx : w^(p^2)=w := by
    have h : w^(p^2-1)=1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one w3).trans dv)
    rw [←Nat.sub_add_cancel (by nlinarith : 1≤p^2),pow_succ,h,one_mul]
  have hh : x^(p^2)+y^(p^2)=x+y := by
    rw [←add_pow_char_pow,sum,mul_pow,wx,show z^(p^2)=z by rw [sq,pow_mul,hz,hz]]
  have d := fixedSign prod (by positivity) hh
  rw [ord] at d
  have s := lower prime.one_lt d
  refine ⟨?_,s⟩
  have e := fixedSum prod prime.one_lt (by rw [ord];exact s)
  rw [←add_pow_char,sum,mul_pow,hz] at e
  have nz : z≠0 := by
    intro he
    rw [he,mul_zero] at sum
    have zero : x^4=1 := by
      have h : x^2= -1 := by linear_combination x*sum - prod
      rw [show 4=2*2 by decide,pow_mul,h];norm_num
    have le := Nat.le_of_dvd (by decide : 0<4) (orderOf_dvd_of_pow_eq_one zero)
    rw [ord] at le
    have h : 7≤7^(j+1) := Nat.le_self_pow (by omega) _
    omega
  have wp := mul_right_cancel₀ nz e
  have ne : w≠1 := by
    intro h;rw [h] at hw
    apply non 3 (by decide) h3
    push_cast;linear_combination hw
  have wo : orderOf w=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one w3)).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
  rw [←wo,orderOf_dvd_iff_pow_eq_one]
  apply mul_right_cancel₀ (show w≠0 by intro h;rw [h] at w3;norm_num at w3)
  rw [←pow_succ,Nat.sub_add_cancel prime.one_lt.le,one_mul,wp]

theorem allFactors (odd : n%2=1) (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1) (z : ZMod n)
    (v : check z j=0) (hp : p.Prime) (d : p ∣ n) :
    3 ∣ p-1 ∧ (7^(j+1) ∣ p-1 ∨ 7^(j+1) ∣ p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) L).comp (ZMod.castHom d (ZMod p))
  have gt := oddPrime odd hp d
  have h₂ : (2:L)≠0 := by
    rw [←Nat.cast_ofNat (R:=L) (n:=2),Ne,CharP.cast_eq_zero_iff L p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have h3 : p≠3 := by intro e;rw [e] at d;omega
  have h7 : p≠7 := by
    have := (dvd_pow_self 7 (Nat.succ_ne_zero j)).trans h
    intro e;rw [e] at d;omega
  obtain ⟨w,hw,hc⟩ := resolve g z v h₂
  apply descend gt h3 h7 (g z) w _ hw hc
  simp [g,←map_pow,ZMod.pow_card]
end Tower
end BitRace.OrbitEnd.Joint.SumGate

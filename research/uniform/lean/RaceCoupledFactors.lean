import RaceCoupledGate

/-! 逐素因子下降，保留二次特征确定的整阶方向。 -/
namespace BitRace.Coupled
open OrbitEnd.Joint OrbitEnd.Joint.SumGate
variable {p n L : ℕ}

theorem three [Fact p.Prime] (hp : 3<p) (four : 4 ∣ L)
    (h : legendreSym p 3 = 1 ∧ L ∣ p-1 ∨ legendreSym p 3 = -1 ∧ L ∣ p+1) :
    3 ∣ p-1 := by
  have h3 : ¬3 ∣ p := fun d => by
    have := ((Nat.dvd_prime (Fact.out : p.Prime)).mp d);omega
  by_contra bad
  have a : legendreSym 3 p = -1 := by
    rw [legendreSym.mod,show (p:ℤ) % (3:ℕ) = 2 by exact_mod_cast (show p%3=2 by omega)]
    decide +kernel
  have z := legendreSym.quadratic_reciprocity (p:=p) (q:=3) (by omega) (by decide) (by omega)
  rw [a,show 3/2=1 by decide,mul_one] at z
  norm_num only [Nat.cast_ofNat] at z
  rcases h with ⟨e,d⟩|⟨e,d⟩
  · have := four.trans d
    rw [e,(Nat.even_iff.mpr (by omega : p/2%2=0)).neg_one_pow] at z
    contradiction
  · have := four.trans d
    rw [e,(Nat.odd_iff.mpr (by omega : p/2%2=1)).neg_one_pow] at z
    norm_num at z

theorem direction [Fact p.Prime] {K : Type} [Field K] [CharP K p] {c e δ : K}
    (hp : 3<p) (sq : δ^2=3) (fc : c^p=c) (fe : e^p=e) (den : c^2-3*e^2≠0)
    (ord : orderOf ((c+δ*e)/(c-δ*e))=L) :
    legendreSym p 3 = 1 ∧ L ∣ p-1 ∨ legendreSym p 3 = -1 ∧ L ∣ p+1 := by
  have odd := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left (by omega)
  let f := ZMod.castHom (dvd_refl p) K
  have leg := congrArg f (legendreSym.eq_pow p 3)
  simp only [map_pow,map_intCast,Int.cast_ofNat,map_ofNat] at leg
  have dp : δ^p=(legendreSym p 3:K)*δ := by
    rw [leg,←sq,←pow_mul,←pow_succ,show 2*(p/2)+1=p by omega]
  have ab : (c+δ*e)*(c-δ*e)≠0 := by
    rw [show (c+δ*e)*(c-δ*e)=c^2-3*e^2 by linear_combination -e^2*sq]
    exact den
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  let x := (c+δ*e)/(c-δ*e)
  have xp : x^p=(c+δ^p*e)/(c-δ^p*e) := by
    unfold x;rw [div_pow,add_pow_char,sub_pow_char (p:=p),mul_pow,fc,fe]
  have nz : ((3:ℤ):ZMod p)≠0 := by
    rw [Int.cast_ofNat,←Nat.cast_ofNat (R:=ZMod p) (n:=3),Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  rw [←ord]
  rcases legendreSym.eq_one_or_neg_one p nz with h|h
  · left;refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change x^(p-1)=1
    apply mul_right_cancel₀ (div_ne_zero ha hb)
    change x^(p-1)*x=1*x
    rw [←pow_succ,Nat.sub_add_cancel (by omega),xp,dp,h,Int.cast_one,one_mul,one_mul]
  · right;refine ⟨h,orderOf_dvd_of_pow_eq_one ?_⟩
    change x^(p+1)=1
    rw [pow_succ,xp,dp,h,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,←sub_eq_add_neg,sub_neg_eq_add]
    unfold x;field_simp

abbrev level (s k : ℕ) := 2^(s+2)*7^(k+1)
abbrev last (s k : ℕ) := 2^(s+1)*7^k

theorem factors {s k : ℕ} (hp : p.Prime) (gt : 3<p) (ne : p≠7) (dv : p ∣ n)
    (c e : ZMod n) (v : gate c e (last s k)=0)
    (prim : ZMod.castHom dv (ZMod p) c≠0 ∨ ZMod.castHom dv (ZMod p) e≠0) :
    3 ∣ p-1 ∧ (level s k ∣ p-1 ∨ level s k ∣ p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  let g := f.comp (ZMod.castHom dv (ZMod p))
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
  have th : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have se : (7:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=7),Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => ne (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).resolve_left hp.ne_one)
  have h := congrArg g v
  rw [mapGate,map_zero] at h
  have nz : g c≠0 ∨ g e≠0 := by simpa [g] using prim
  have den := unit two th (by unfold last;positivity) h nz
  obtain ⟨δ,sq⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0<2)
  have ord := (decideGate two se sq den (s+1) k).mp h
  have fix (z : ZMod n) : g z ^ p=g z := by simp [g,←map_pow,ZMod.pow_card]
  have sign := direction gt sq (fix c) (fix e) den ord
  have four : 4 ∣ level s k := dvd_mul_of_dvd_left (show 2^2 ∣ 2^(s+2) from pow_dvd_pow 2 (by omega)) _
  exact ⟨three gt four sign,sign.imp And.right And.right⟩

theorem lift {s k : ℕ} (two : 2≤n) (odd : n%2=1) (a : 3 ∣ n-1) (h : level s k ∣ n+1)
    (w : ZMod n) (v : gate w 1 (last s k)=0) : Aligned n 3 (level s k) := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have gt : 3<p := by
    have := hp.two_le
    by_contra! l
    interval_cases p <;> omega
  have ne : p≠7 := by
    have := (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.succ_ne_zero k)) (2^(s+2))).trans h
    intro e;rw [e] at d;omega
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨by decide,a,p,hp,d,factors hp gt ne d w 1 v (.inr (by rw [map_one];exact one_ne_zero))⟩

end BitRace.Coupled

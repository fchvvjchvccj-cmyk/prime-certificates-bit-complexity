import GaussWindow

/-! 用加法阶取出一个真实可见的方向。适用于任意与指数互素的模数。 -/
namespace BitRace.GaussGate
open BitRace.Hidden BitRace.Recover BitRace.TwinTrace

def slope {A : Type*} [CommRing A] (x : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | j+2 => x*slope x (j+1)-slope x j+2

theorem factor {A : Type*} [CommRing A] (x : A) (j : ℕ) :
    D x j-2=(x-2)*slope x j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [D,slope]
  | one => simp [D,slope]
  | more j a b =>
    rw [D,slope]
    linear_combination x*b-a

theorem atTwo {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {x : A} (h : f x=2) (j : ℕ) : f (slope x j)=(j:B)^2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [slope]
  | one => simp [slope]
  | more j a b =>
    rw [slope,map_add,map_sub,map_mul,h,a,b,map_ofNat]
    push_cast
    ring

theorem stable {n j : ℕ} (pos : 0<n) (cp : j.Coprime n)
    (x : ZMod n) (ne : x≠2) (hit : D x j=2) :
    ∃ p, Nat.Prime p ∧ ∃ dv : p ∣ n, ZMod.castHom dv (ZMod p) x ≠ 2 := by
  let : NeZero n := ⟨pos.ne'⟩
  let t := x-2
  have nz : addOrderOf t ≠ 1 := by
    intro h
    have u := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf t ∣ 1 by rw [h])
    exact ne (sub_eq_zero.mp (by simpa using u : t=0))
  obtain ⟨p,hp,e⟩ := Nat.exists_prime_and_dvd nz
  have dv : p ∣ n := e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,dv,?_⟩
  let f := ZMod.castHom dv (ZMod p)
  intro bad
  have z := atTwo f bad j
  have ann : t * slope x j=0 := by rw [show t=x-2 from rfl,← factor,hit,sub_self]
  have zero : f (slope x j)=0 := by
    rw [←ZMod.natCast_zmod_val (slope x j),map_natCast,ZMod.natCast_eq_zero_iff]
    exact e.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,ann]))
  have pj := (ZMod.natCast_eq_zero_iff j p).mp (sq_eq_zero_iff.mp (z.symm.trans zero))
  exact hp.not_dvd_one (by rw [← cp.gcd_eq_one]; exact Nat.dvd_gcd pj dv)

theorem witness {n r : ℕ} (pos : 0<n) (odd : ¬ 2 ∣ n) (rp : r.Prime)
    (cp : r.Coprime n) (x : ZMod n) (ne : x≠2) (hit : D x r=2) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ Signed r p := by
  obtain ⟨p,hp,pn,u⟩ := stable pos cp x ne hit
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom pn (ZMod p)
  let g := algebraMap (ZMod p) L
  have unit : g (f x)-2≠0 := by
    intro e
    apply u
    apply g.injective
    rw [map_ofNat]
    exact sub_eq_zero.mp e
  have ht := congrArg (g.comp f) hit
  rw [(mapTrace _ _ _).1,map_ofNat] at ht
  have two : (2:L) ≠ 0 := by
    intro h
    have z : ((2:ℕ):L)=0 := by simpa using h
    have d := (CharP.cast_eq_zero_iff L p _).mp z
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one) ▸ pn)
  exact ⟨p,hp,pn,oddLocal (g (f x)) (by rw [← map_pow,ZMod.pow_card]) two rp unit ht⟩

theorem sound {n r H : ℕ} (rp : r.Prime) (ro : r%2=1)
    (hh : 1≤H) (bound : Window r H) (shape : n+1=2*H*r*(4*r-3))
    (x : ZMod n) (ne : x≠2) (hit : D x r=2) : n.Prime := by
  have odd : ¬ 2 ∣ n := by
    have : 2 ∣ n+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    omega
  have cp : r.Coprime n := rp.coprime_iff_not_dvd.mpr (by
    intro h
    have d : r ∣ n+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact rp.not_dvd_one (by simpa using Nat.dvd_sub d h))
  exact finish rp ro hh bound shape (witness (by omega) odd rp cp x ne hit)

end BitRace.GaussGate

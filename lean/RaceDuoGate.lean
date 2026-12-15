import RaceDuoRate

/-! 先用两个雅可比符号分流。素数上精确排除后继总迹失败，
    合数上只拒绝当前参数。总幂和总迹仍是接受的必要检查。 -/
namespace BitRace.PlusTrace.Duo

def sign (n a : ℕ) : ZMod n :=
  (Prefix.symbol n ((a+n-2)%n) : ZMod n) * (Prefix.symbol n ((a+2)%n) : ZMod n)

def openWord (n a : ℕ) : Bool :=
  if h : 0<n then
    letI : NeZero n := ⟨h.ne'⟩
    decide (0<a ∧ a<n ∧ sign n a ≠ 1)
  else false

variable {p : ℕ} [Fact p.Prime]

theorem sign_eq (hp : 2<p) (a : ℕ) :
    sign p a = ((a:ZMod p)^2-4)^(p/2) := by
  have pr := (Fact.out : p.Prime)
  have ho := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  rw [sign,Prefix.correct ho (Nat.mod_lt _ pr.pos).le,Prefix.correct ho (Nat.mod_lt _ pr.pos).le,
    Prefix.euler pr,Prefix.euler pr,← mul_pow,ZMod.natCast_mod,ZMod.natCast_mod,
    Nat.cast_sub (by omega : 2≤a+p),Nat.cast_add,Nat.cast_add,ZMod.natCast_self,
    Nat.cast_ofNat]
  congr 1
  ring

theorem swap_iff {K : Type} [Field K] [CharP K p] (hp : 2<p) {x y : K}
    (hw : x*y=1) (hs : (x+y)^p=x+y) :
    x^(p+1)=1 ↔ ((x+y)^2-4)^(p/2)≠1 := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have hd : (x+y)^2-4=(x-y)^2 := by linear_combination 4*hw
  rw [add_pow_char] at hs
  have he : ((x+y)^2-4)^(p/2)*(x-y)=x^p-y^p := by
    rw [hd,← pow_mul,← pow_succ,show 2*(p/2)+1=p by omega,sub_pow_char]
  have hxy : x^(p+1)=1 ↔ x^p=y := by
    rw [pow_succ,← hw]
    constructor
    · intro h
      apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hw)
      rw [h,mul_comm]
    · intro h;rw [h,mul_comm]
  rw [hxy]
  constructor
  · intro h hh
    have hu : x=y := by
      have h₂ : (2:K)≠0 := by
        rw [← Nat.cast_ofNat (R := K) (n := 2),Ne,CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by decide) hp
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h₂
      rw [mul_zero]
      rw [hh,one_mul] at he
      linear_combination he-hs+2*h
    rw [hd,hu,sub_self,zero_pow (by decide : 2≠0),zero_pow (by omega : p/2≠0)] at hh
    exact zero_ne_one hh
  · intro h
    have hy : x^p*y^p=1 := by rw [← mul_pow,hw,one_pow]
    have ht : (x^p-x)*(x^p-y)=0 := by linear_combination x^p*hs-hy+hw
    rcases mul_eq_zero.mp ht with hh|hh
    · have h₁ := sub_eq_zero.mp hh
      by_cases ha : x=y
      · exact h₁.trans ha
      exfalso
      apply h
      apply mul_right_cancel₀ (sub_ne_zero.mpr ha)
      rw [he,one_mul]
      linear_combination 2*h₁-hs
    · exact sub_eq_zero.mp hh

theorem gate (hp : 2<p) (a : ZMod p) :
    openWord p a.val=true ↔ a≠0 ∧ (pair a (p+1)).1=2 := by
  have pr := (Fact.out : p.Prime)
  obtain ⟨x,y,hw,hs⟩ := roots (two hp) (embed p a)
  have hh := swap_iff hp hw (show (x+y)^p=x+y by rw [hs];exact fixed _)
  have he : (pair a (p+1)).1=2 ↔ x^(p+1)=1 := by
    rw [← (embed p).injective.eq_iff,(pair_map _ _ _).1,map_ofNat,← hs,trace_iff hw]
  have ha : 0<a.val ↔ a≠0 := by rw [Nat.pos_iff_ne_zero,Ne,Ne,ZMod.val_eq_zero]
  simp only [openWord,dite_eq_left pr.pos,decide_eq_true_eq,ha,ZMod.val_lt,true_and,he,hh,
    sign_eq hp,ZMod.natCast_zmod_val,hs]
  have hq : ((embed p a)^2-4)^(p/2) = embed p ((a^2-4)^(p/2)) := by
    rw [map_pow,map_sub,map_pow,map_ofNat]
  simp only [hq,Ne,← map_one (embed p),(embed p).injective.eq_iff]

end BitRace.PlusTrace.Duo

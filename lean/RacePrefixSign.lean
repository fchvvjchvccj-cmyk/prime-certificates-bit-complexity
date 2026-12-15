import RacePlusFast

/-! 从相邻两个雅可比符号直接生成后继迹参数。
    扩域平方根只用于证明，程序中既不抽样也不求域平方根。 -/

namespace BitRace.PlusTrace.Prefix

variable {p s u t : ℕ}

def seed (t : ℕ) := 4*t-2

def Good (p t : ℕ) : Prop :=
  1 ≤ t ∧ jacobiSym (t : ℤ) p = -1 ∧ jacobiSym ((t-1 : ℕ) : ℤ) p = 1

theorem euler (hp : p.Prime) (j : ℕ) :
    (jacobiSym (j : ℤ) p : ZMod p) = (j : ZMod p)^(p/2) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow,Int.cast_natCast]

theorem root_frob (hp : p.Prime) (ho : Odd p) {L : Type} [Field L] [Algebra (ZMod p) L]
    {r : L} (hr : r^2 = (t : L)) : r^p = (jacobiSym (t : ℤ) p : L)*r := by
  have hj := congrArg (algebraMap (ZMod p) L) (euler hp t)
  simp only [map_intCast,map_pow,map_natCast] at hj
  have he : 2*(p/2)+1 = p := by obtain ⟨i,hi⟩ := ho; omega
  rw [hj,← hr,← pow_mul,← pow_succ,he]

theorem gate (hp : p.Prime) (hn : p+1 = 2^(s+2)*u) (ho : Odd p)
    (ht : Good p t) : Gate p (seed t) s u := by
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure (ZMod p)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t : L) (by decide : 0 < 2)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((t-1 : ℕ) : L) (by decide : 0 < 2)
  have h₁ := root_frob hp ho hr
  have h₂ := root_frob hp ho hq
  rw [ht.2.1,Int.cast_neg,Int.cast_one,neg_one_mul] at h₁
  rw [ht.2.2,Int.cast_one,one_mul] at h₂
  rw [Nat.cast_sub ht.1,Nat.cast_one] at hq
  let v := r+q
  let w := r-q
  have hw : v*w=1 := by unfold v w;linear_combination hr - hq
  have hf : v^p = -w := by unfold v w;rw [add_pow_char,h₁,h₂];ring
  have hm : v^(p+1) = -1 := by rw [pow_succ,hf,neg_mul,mul_comm w,hw]
  let k := 2^s*u
  have hk : 2*(k*2) = p+1 := by unfold k;rw [hn,pow_add];ring
  have hs : (seed t : L) = v^2+w^2 := by
    have ht₀ := ht.1
    rw [seed,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    unfold v w
    linear_combination -2*hr - 2*hq
  have hh : v^2*w^2 = 1 := by rw [← mul_pow,hw,one_pow]
  unfold Gate
  let f := algebraMap (ZMod p) L
  apply f.injective
  rw [map_zero,(pair_map f _ _).1,map_natCast,hs,pair_eq hh]
  change (v^2)^k+(w^2)^k=0
  have hv : v ≠ 0 := left_ne_zero_of_mul_eq_one hw
  apply mul_right_cancel₀ (pow_ne_zero k (pow_ne_zero 2 hv))
  rw [add_mul,← sq,← pow_mul,← pow_mul,hk,hm,← mul_pow,mul_comm (w^2),hh,one_pow,
    zero_mul,neg_add_cancel]

theorem prime_win (hp : p.Prime) (hn : p+1 = 2^(s+2)*u) (ho : Odd p)
    (hu : Odd u) (hc : u < (2^(s+2))^2) (ht : Good p t) :
    test p (seed t) s u = true :=
  (pass hn ho hu hc).mpr ⟨hp,gate hp hn ho ht⟩

end BitRace.PlusTrace.Prefix

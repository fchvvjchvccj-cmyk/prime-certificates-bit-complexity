import HighPool

/-! 给定模素数的精确阶，逐素因子的幂等式与整条轨道约束等价。 -/
namespace BitRace.OrbitEnd.Credit.High

variable {n p h d r : ℕ}

def uniform (n h r : ℕ) := ∀ q : ℕ, q.Prime → q ∣ n → q^r ≡ 1 [MOD h]

theorem exactOrbit (ph : h.Prime) (hr : 0<r) (root : IsPrimitiveRoot (n:ZMod h) r) :
    Restriction n h ↔ uniform n h r := by
  have : Fact h.Prime := ⟨ph⟩
  have : NeZero r := ⟨hr.ne'⟩
  have cp : n.Coprime h := (ZMod.isUnit_iff_coprime n h).mp (root.isUnit hr.ne')
  constructor
  · intro ok q pq dv
    obtain ⟨i,_,e⟩ := ok.2.2 q pq dv
    apply (e.pow r).trans
    rw [←pow_mul,mul_comm,pow_mul,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,
      root.pow_eq_one,one_pow,Nat.cast_one]
  · intro ok
    refine ⟨ph.one_lt,cp,?_⟩
    intro q pq dv
    have t := ok q pq dv
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at t
    obtain ⟨i,lt,e⟩ := root.eq_pow_of_pow_eq_one t
    exact ⟨i,by rwa [←root.eq_orderOf],
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow,e])⟩

theorem exactPacket (ph : h.Prime) (hr : 0<r) (root : IsPrimitiveRoot (n:ZMod h) r)
    (x : Bool) : Packet.Valid n d ⟨h,x⟩ ↔
      uniform n h r ∧ r ∣ 2*d ∧ (x=true → r ∣ d) := by
  have test (j : ℕ) : n^j ≡ 1 [MOD h] ↔ r ∣ j := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,root.eq_orderOf,
      orderOf_dvd_iff_pow_eq_one]
  change (h.Prime ∧ (Restriction n h ∧ n^(2*d) ≡ 1 [MOD h]) ∧
    (x=true → n^d ≡ 1 [MOD h])) ↔ _
  simp only [ph,true_and,exactOrbit ph hr root,test,and_assoc]

end BitRace.OrbitEnd.Credit.High

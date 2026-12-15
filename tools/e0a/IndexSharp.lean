import IndexNine

/-! 总分 28 可达，给出一个满足全部轨道和阶条件的素数例。 -/
namespace BitRace.OrbitEnd.Credit.Index

def exampleList : List Packet :=
  [⟨2,true⟩,⟨3,true⟩,⟨5,false⟩,⟨7,true⟩,⟨13,false⟩,⟨19,true⟩,⟨37,false⟩]

theorem fromPrime {n h k : ℕ} {u : Bool}
    (pr : n.Prime) (ph : h.Prime) (cp : n.Coprime h) (hk : 0<k)
    (p : IsPrimitiveRoot (n:ZMod h) k) (idx : h-1≤2*k)
    (all : k ∣ 18) (dup : u=true → k ∣ 9) :
    Packet.Valid n 9 ⟨h,u⟩ ∧ Limited n 2 h := by
  have lift (m : ℕ) (dv : k ∣ m) : n^m ≡ 1 [MOD h] := by
    obtain ⟨j,rfl⟩ := dv
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,pow_mul,p.pow_eq_one,one_pow]
  refine ⟨⟨ph,⟨⟨ph.one_lt,cp,?_⟩,lift 18 all⟩,fun x => lift 9 (dup x)⟩,?_⟩
  · intro q pq dv
    have e := (pr.eq_one_or_self_of_dvd q dv).resolve_left pq.ne_one
    change ∃ i < orderOf (n:ZMod h), q ≡ n^i [MOD h]
    rw [e,←p.eq_orderOf]
    by_cases one : k=1
    · exact ⟨0,hk,by rw [pow_zero];simpa [one] using lift k (dvd_refl k)⟩
    exact ⟨1,by omega,by rw [pow_one]⟩
  · rwa [Limited,←p.eq_orderOf]

theorem witness (a : Packet) (ha : a ∈ exampleList) :
    Packet.Valid 4729 9 a ∧ Limited 4729 2 a.h := by
  have p : Nat.Prime 4729 := by norm_num
  simp only [exampleList,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply fromPrime (k:=1) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by omega⟩
  · apply fromPrime (k:=1) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by omega⟩
  · apply fromPrime (k:=2) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i;decide⟩
  · apply fromPrime (k:=3) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩
  · apply fromPrime (k:=6) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩
  · apply fromPrime (k:=9) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩
  · apply fromPrime (k:=18) p <;> try decide
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro i lo hi;interval_cases i <;> decide⟩

theorem sharp : Good 4729 9 exampleList ∧ (∀ a ∈ exampleList, Limited 4729 2 a.h) ∧
    total exampleList=28 :=
  ⟨⟨by simp [Ordered,exampleList],fun a ha => (witness a ha).1⟩,
    fun a ha => (witness a ha).2,by decide⟩

end BitRace.OrbitEnd.Credit.Index

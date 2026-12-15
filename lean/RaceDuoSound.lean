import RaceDuoGrid

/-! 在最小素因子上同时读取普通幂与迹的投影阶。
    余数树判为单位的差，在任一素因子上都不可能消失。 -/
namespace BitRace.PlusTrace.Duo
variable {R K : Type} [CommRing R] [Field K] {v w : K} {n a e : ℕ}

theorem large (f : ℕ → R) (g : R →+* K) (h : IsUnit (packet f e))
    (x : K) (hpos : 0<orderOf (x^2))
    (period : ∀ i d : ℕ, x^(2*d)=1 → g (f (i+d))=g (f i)) :
    side e ^ 2 < orderOf (x^2) := by
  by_contra! ht
  obtain ⟨j,hj,i,hi,he⟩ := index hpos ht
  have hv := (((packet_iff f e).mp h _ hj _ hi).map g).ne_zero
  rw [map_sub,he,period i _ (by rw [pow_mul,pow_orderOf_eq_one]),sub_self] at hv
  contradiction

theorem period (h : v*w=1) (i d : ℕ) (hd : v^(2*d)=1) :
    right (v+w) (i+d)=right (v+w) i := by
  have hw : w^(2*d)=1 := by
    have he : v^(2*d)*w^(2*d)=1 := by rw [← mul_pow,h,one_pow]
    rwa [hd,one_mul] at he
  simp [right,pair_eq h,mul_add,pow_add,hd,hw]

theorem sound (ht : check n a=true) : n.Prime := by
  have hn : 0<n := by by_contra! hh;rw [Nat.eq_zero_of_le_zero hh] at ht;simp [check] at ht
  obtain ⟨h₂,ho,_,hm,hv,hL,hR⟩ := (check_iff hn).mp ht
  by_contra hc
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdn : d ∣ n := Nat.minFac_dvd _
  have hs : d^2 ≤ n := Nat.minFac_sq_le_self hn hc
  have hd₂ : 2<d := by
    have := hd.two_le
    by_contra! hh
    rw [show d=2 by omega] at hdn
    omega
  let : Fact d.Prime := ⟨hd⟩
  let f := (algebraMap (ZMod d) (Ext d)).comp (ZMod.castHom hdn (ZMod d))
  let A := f (a:ZMod n)
  have hf : A^d=A := by
    simp only [A,f,map_natCast]
    simpa only [map_natCast] using fixed (a:ZMod d)
  have hm' : A^(n-1)=1 := by rw [show A=f (a:ZMod n) by rfl,← map_pow,hm,map_one]
  have ha : A≠0 := by
    intro he
    rw [he,zero_pow (by omega : n-1≠0)] at hm'
    exact zero_ne_one hm'
  have he : A^(d-1)=1 := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ,Nat.sub_add_cancel hd.one_lt.le,hf,one_mul]
  obtain ⟨v,w,hw,hz⟩ := roots (two hd₂) A
  have hh : v^(n+1)=1 := by
    apply (trace_iff hw _).mp
    rw [hz,← (pair_map f (a:ZMod n) _).1,hv,map_ofNat]
  have ho' := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have hx := orderDiv (Nat.even_iff.mpr (by omega)) hm'
  have hy := orderDiv (Nat.even_iff.mpr (by omega)) hh
  have hxa := large _ f hL A (by
    have := Nat.pos_of_dvd_of_pos hx (by omega)
    omega) (by
      intro i k h
      simp only [left,EuclidStrip.binary_eq,map_pow,mul_add,pow_add,map_mul]
      change A^(2*i)*A^(2*k)=A^(2*i)
      rw [h,mul_one])
  have hya := large _ f hR v (by
    have := Nat.pos_of_dvd_of_pos hy (by omega)
    omega) (by
      intro i k h
      simp only [right,(pair_map f _ _).1]
      rw [← show v+w=f (a:ZMod n) from hz]
      exact period hw i k h)
  have hside := sides hw (show (v+w)^d=v+w by rw [hz,hf])
  obtain ⟨q,hq⟩ := hdn
  have hpq : d≤q := Nat.le_of_mul_le_mul_left (by rwa [← sq,← hq]) hd.pos
  exact incompatible hq hd.one_lt hpq (fits n) hxa hya hx
    (orderDiv (Nat.even_iff.mpr (by omega)) he) hy
    (hside.imp (fun h => orderDiv (Nat.even_iff.mpr (by omega)) h)
      (fun h => orderDiv (Nat.even_iff.mpr (by omega)) h))

end BitRace.PlusTrace.Duo

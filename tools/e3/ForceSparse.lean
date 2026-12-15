import tools.e3.CoverSingle

/-! 分圆分支的稀疏候选。余因子本身不必为素数。 -/
namespace BitRace.Replay.Composite.CoverOrder
open ShapeTest.Power
variable {r d g b p q i j t : ℕ}

theorem primitive (pr : r.Prime) (ro : Odd r) (hd : 0 < d) (exc : ¬ r ∣ 2^d-1)
    (dv : g ∣ 2^(d*r)-1) (big : 2^d-1 < g) :
    ∃ h : ℕ, 0 < h ∧ (1+2*r*h).Prime ∧ 1+2*r*h ∣ g := by
  let S := ∑ i ∈ Finset.range r, (2^d)^i
  have ge : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have prod : S * (2^d-1)+1 = 2^(d*r) := by
    have a := geom_sum_mul_add (2^d-1 : ℕ) r
    rw [Nat.sub_add_cancel (by omega)] at a
    rwa [pow_mul]
  have bad : ¬g.Coprime S := by
    intro h
    rw [← prod,Nat.add_sub_cancel] at dv
    exact big.not_ge (Nat.le_of_dvd (by omega) (h.dvd_of_dvd_mul_left dv))
  have witness : ∃ l : ℕ, l.Prime ∧ l ∣ g ∧ l ∣ S := by
    by_contra! no
    exact bad (Nat.coprime_of_dvd no)
  obtain ⟨l,pl,lg,ls⟩ := witness
  have z : (2^d)^r ≡ 1 [MOD l] := by
    rw [← pow_mul]
    apply Nat.ModEq.symm
    exact (Nat.modEq_iff_dvd' (by rw [← prod];omega : 1 ≤ 2^(d*r))).mpr (lg.trans dv)
  have ne : ¬ 2^d ≡ 1 [MOD l] := by
    intro a
    have x : S ≡ r [MOD l] := by
      have y := Nat.ModEq.sum (s:=Finset.range r) (f:=fun i => (2^d)^i)
        (g:=fun i => 1^i) (fun i _ => a.pow i)
      simpa [S] using y
    have e := (Nat.prime_dvd_prime_iff_eq pl pr).mp ((x.dvd_iff dvd_rfl).mp ls)
    exact exc (e ▸ (Nat.modEq_iff_dvd' (show 1 ≤ 2^d by omega)).mp a.symm)
  let : Fact l.Prime := ⟨pl⟩
  let x : ZMod l := ↑(2^d : ℕ)
  have y : x^r=1 := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at z
    exact z
  have nz : x ≠ 0 := by
    intro h;rw [h,zero_pow pr.ne_zero] at y;exact zero_ne_one y
  have nl : l ≠ 2 := by
    intro e
    apply nz
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (e.symm ▸ dvd_pow_self 2 hd.ne')
  have o : orderOf x=r := by
    apply (pr.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr y)).resolve_left
    intro e
    apply ne
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    exact orderOf_eq_one_iff.mp e
  have a := ZMod.orderOf_dvd_card_sub_one nz
  rw [o] at a
  have twice : 2 ∣ l-1 := by have := pl.eq_two_or_odd.resolve_left nl;omega
  obtain ⟨h,hh⟩ := (Nat.coprime_two_left.mpr ro).mul_dvd_of_dvd_of_dvd twice a
  have := pl.one_lt
  have e : 1+2*r*h=l := by omega
  refine ⟨h,?_,e.symm ▸ pl,by rw [e];exact lg⟩
  by_contra! no
  rw [show h=0 by omega,mul_zero] at hh
  omega

theorem sparse (pr : r.Prime) (ro : Odd r) (hd : 0 < d) (exc : ¬ r ∣ 2^d-1)
    (split : b=d*r+1) (hp : p.Prime) (eq : ones b=p*q)
    (left : p=1+2*b*i) (right : q=1+2*b*j) (proper : 1 < q)
    (many : 2*b*(2^d-1) < Nat.gcd (p-1) (q-1)) :
    ∃ h u : ℕ, 0<h ∧ 0<u ∧ (1+2*r*h).Prime ∧ q=1+2*b*(1+2*r*h)*u := by
  have common : Nat.gcd (p-1) (q-1) = 2*b*Nat.gcd i j := by
    rw [left,right,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.gcd_mul_left]
  rw [common] at many
  have lo := Nat.lt_of_mul_lt_mul_left many
  have dv := Nat.gcd_dvd_right (p-1) (ones b-1)
  rw [complement hp eq,common] at dv
  have e : ones b-1=2*(2^(d*r)-1) := by
    rw [ones,split,pow_succ];omega
  rw [e,mul_assoc] at dv
  have cv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv
  obtain ⟨h,pos,ok,f⟩ := primitive pr ro hd exc ((dvd_mul_left _ _).trans cv) lo
  obtain ⟨u,hu⟩ := f.trans (Nat.gcd_dvd_right i j)
  refine ⟨h,u,pos,?_,ok,?_⟩
  · by_contra! no
    rw [show u=0 by omega,mul_zero] at hu
    rw [hu,mul_zero] at right
    omega
  rw [right,hu,← mul_assoc]

end BitRace.Replay.Composite.CoverOrder

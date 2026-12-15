import Mathlib

/-! 辅助素数的半阶分支。只需一个二次同余和分母的单位证据，允许输入含重因子。 -/

namespace BitRace.NormOrbit

variable {p h n : ℕ} {x y : ℤ}

def disc (h : ℕ) : ℤ := (-1)^(h/2)*h

theorem reciprocity [Fact p.Prime] [Fact h.Prime] (po : Odd p) (ho : Odd h)
    (ne : p ≠ h) : legendreSym h p = legendreSym p (disc h) := by
  have op := Nat.odd_iff.mp po
  have oh := Nat.odd_iff.mp ho
  have pn : p ≠ 2 := by omega
  have hn : h ≠ 2 := by omega
  have a := legendreSym.quadratic_reciprocity pn hn ne
  unfold disc
  rcases Nat.even_or_odd (h/2) with e|e
  · rw [e.neg_one_pow,one_mul]
    exact legendreSym.quadratic_reciprocity_one_mod_four (by
      obtain ⟨k,hk⟩ := e;omega : h%4=1) pn |>.symm
  · rw [e.neg_one_pow,legendreSym.mul,legendreSym.at_neg_one pn,ZMod.χ₄_eq_neg_one_pow op]
    rw [mul_comm (p/2),pow_mul,e.neg_one_pow] at a
    have nz : (h:ZMod p) ≠ 0 := by
      intro z
      rcases (Nat.dvd_prime (Fact.out : h.Prime)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp z) with l|l
      · exact (Fact.out : p.Prime).ne_one l
      · exact ne l
    have sq : (legendreSym p h)^2=1 := by
      rw [pow_two,← legendreSym.mul]
      have val : ((↑h * ↑h : ℤ) : ZMod p) = (h:ZMod p)*h := by simp
      apply (legendreSym.eq_one_iff p (by rw [val];exact mul_ne_zero nz nz)).mpr
      exact ⟨h,val⟩
    rw [← a,mul_assoc,← pow_two,sq,mul_one]

theorem local_power (hp : p.Prime) (hh : h.Prime) (ho : Odd h) (odd : Odd n)
    (cp : n.Coprime h) (dv : p ∣ n) (unit : IsUnit (y:ZMod n))
    (root : (x:ZMod n)^2 = (disc h:ZMod n)*(y:ZMod n)^2) : (p:ZMod h)^(h/2)=1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact h.Prime := ⟨hh⟩
  have pc := cp.of_dvd_left dv
  have ne : p ≠ h := fun e => hp.ne_one ((Nat.coprime_self p).mp (e.symm ▸ pc))
  let f := ZMod.castHom dv (ZMod p)
  have y0 : (y:ZMod p) ≠ 0 := by simpa using (unit.map f).ne_zero
  have r : (x:ZMod p)^2 = (disc h:ZMod p)*(y:ZMod p)^2 := by
    simpa only [map_pow,map_mul,map_intCast] using congrArg f root
  have h0 : (h:ZMod p) ≠ 0 := fun e => (hp.coprime_iff_not_dvd.mp pc)
    ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have dn : (disc h:ZMod p) ≠ 0 := by
    unfold disc
    push_cast
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  have sqr : IsSquare (disc h:ZMod p) := by
    refine ⟨(x:ZMod p)/y,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ y0)]
    exact r.symm
  have s := (legendreSym.eq_one_iff p dn).mpr sqr
  rw [← reciprocity (odd.of_dvd_nat dv) ho ne] at s
  have e := legendreSym.eq_pow h p
  rw [s,Int.cast_one,Int.cast_natCast] at e
  exact e.symm

theorem restricts (hh : h.Prime) (ho : Odd h) (odd : Odd n)
    (cp : n.Coprime h) (unit : IsUnit (y:ZMod n))
    (root : (x:ZMod n)^2 = (disc h:ZMod n)*(y:ZMod n)^2)
    (period : IsPrimitiveRoot (n:ZMod h) (h/2)) :
    ∀ p : ℕ, p.Prime → p ∣ n → ∃ i < h/2, n^i ≡ p [MOD h] := by
  let : Fact h.Prime := ⟨hh⟩
  let : NeZero (h/2) := ⟨by have := hh.two_le;omega⟩
  intro p hp dv
  obtain ⟨i,hi,e⟩ := period.eq_pow_of_pow_eq_one (local_power hp hh ho odd cp dv unit root)
  exact ⟨i,hi,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow,e])⟩

end BitRace.NormOrbit

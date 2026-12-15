import tools.e3.Zero

/-! Once all prime divisors of a factor occur in f, the retained
product can grow without another modpow or multiplication of differences.
In particular, repeated prime entries can be skipped after the first keep. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {n p a e f c q u v : ℕ} {seen : Bool} {auth : ℕ → Bool}

/-- No coprimality between the old retained product and the extra
factor is needed. Every prime divisor of q is already represented. -/
theorem enlarge (dv : q ∣ f) (t : Tracks n a e f c) : Tracks n a e (f*q) c := by
  refine ⟨t.unit,t.paid,?_⟩
  intro hg r pr hr
  exact t.forces hg r pr ((pr.dvd_mul.mp hr).elim id (fun h => h.trans dv))

theorem vanishes (dv : q ∣ f) (t : Zero.Vanish n a e f c) :
    Zero.Vanish n a e (f*q) c := by
  intro r pr hr
  exact t r pr ((pr.dvd_mul.mp hr).elim id (fun h => h.trans dv))

theorem descends (hn : 1 < n) (h : a^(e*q) ≡ 1 [MOD n]) :
    (a^e % n)^q % n = 1 := by
  have u := (Nat.mod_modEq (a^e) n).pow q
  rw [← pow_mul] at u
  have he := u.trans h
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hn] at he

theorem ascends (hn : 1 < n) (h : (a^e % n)^q % n = 1) :
    a^(e*q) ≡ 1 [MOD n] := by
  have u := (Nat.mod_modEq (a^e) n).pow q
  rw [← pow_mul] at u
  apply u.symm.trans
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]

def confirm (n q v : ℕ) :=
  if q=2 then decide (v=n-1) else decide ((Binary.compute n v q).1=1)

theorem square_ok (hn : 1 < n) (h : v = n-1) : v^2 % n = 1 := by
  have hv : (v : ZMod n) = -1 := by
    rw [h,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one,ZMod.natCast_self,zero_sub]
  have he : v^2 ≡ 1 [MOD n] := power_one_iff.mp (by rw [hv];ring)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hn] at he

theorem sign (hp : p.Prime) (lt : v < p) (ne : v ≠ 1) (h : v^2 % p = 1) :
    v = p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have sq : (v : ZMod p)^2 = 1 := power_one_iff.mpr (by
    rwa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt])
  rcases sq_eq_one_iff.mp sq with one|neg
  · have : (v : ZMod p) = ((1 : ℕ) : ZMod p) := by rwa [Nat.cast_one]
    exact (ne (((ZMod.natCast_eq_natCast_iff _ _ _).mp this).eq_of_lt_of_lt lt hp.one_lt)).elim
  · have he : (v : ZMod p) = ((p-1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hp.pos,Nat.cast_one,ZMod.natCast_self,zero_sub,neg]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt lt (by have := hp.pos;omega)

theorem checked (hn : 1 < n) (h : confirm n q v = true) : v^q % n = 1 := by
  unfold confirm at h
  split at h
  next ht => rw [ht];exact square_ok hn (of_decide_eq_true h)
  next => rw [Binary.value] at h;exact of_decide_eq_true h

theorem confirmed (hp : p.Prime) (unit : a^(e*q) ≡ 1 [MOD p]) (ne : a^e%p ≠ 1) :
    confirm p q (a^e%p) = true := by
  have u := descends hp.one_lt unit
  unfold confirm
  split
  next ht =>
    rw [ht] at u
    exact decide_eq_true (sign hp (Nat.mod_lt _ hp.pos) ne u)
  next =>
    rw [Binary.value]
    exact decide_eq_true u

end BitRace.ShortOrder.Prefix.Reuse

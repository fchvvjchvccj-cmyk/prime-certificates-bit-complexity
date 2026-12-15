import tools.e3.DuoFamily

/-! 直接在原标记字与基数的平移量上求雅可比。入口只需要基数的二倍余数。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}
variable {R X : ℕ}

theorem scale_symbol (ho : Odd n) : jacobiSym (radix n : ℤ) n = 1 := by
  have h : (2:ℤ).gcd ↑n = 1 := by
    rw [show (2:ℤ) = ↑(2:ℕ) by rfl,Int.gcd_natCast_natCast]
    exact Nat.coprime_two_left.mpr ho
  unfold radix
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.pow_left,jacobiSym.pow_left,
    show 16384 = 2*8192 by decide,pow_mul,jacobiSym.sq_one h,one_pow,one_pow]

theorem raw_eq (ho : Odd n) (hx : x < n) (hy : y < n)
    (e : x ≡ y*radix n [MOD n]) : Prefix.symbol n x = Prefix.symbol n y := by
  rw [Prefix.correct (Nat.odd_iff.mp ho) hx.le,Prefix.correct (Nat.odd_iff.mp ho) hy.le]
  have hh : jacobiSym (x:ℤ) n = jacobiSym (↑(y*radix n:ℕ)) n :=
    jacobiSym.mod_left' (by rw [← Int.natCast_mod,← Int.natCast_mod];exact congrArg Nat.cast e)
  rw [hh,Nat.cast_mul,jacobiSym.mul_left,scale_symbol ho,mul_one]

theorem shifted (hn : 2 < n) (ho : Odd n) (ha : X ≡ a*radix n [MOD n]) :
    minus n X ≡ ((a+n-2)%n)*radix n [MOD n] ∧
    plus n X ≡ ((a+2)%n)*radix n [MOD n] := by
  have lt : delta n < n := Nat.mod_lt _ ho.pos
  have mod : delta n ≡ 2*radix n [MOD n] := Nat.mod_modEq _ _
  have dn : n ≡ n*radix n [MOD n] :=
    (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right n _)).symm
  constructor
  · apply (Nat.mod_modEq _ _).trans
    apply Nat.ModEq.trans _ (((Nat.mod_modEq (a+n-2) n).mul_right _).symm)
    rw [Nat.sub_mul,add_mul]
    exact Nat.ModEq.sub (by omega) (by rw [← add_mul];gcongr;omega) (ha.add dn) mod
  · apply (Nat.mod_modEq _ _).trans
    apply Nat.ModEq.trans _ (((Nat.mod_modEq (a+2) n).mul_right _).symm)
    rw [add_mul];exact ha.add mod

theorem signs (hn : 2 < n) (ho : Odd n) (ha : X ≡ a*radix n [MOD n]) :
    Prefix.symbol n (minus n X) = Prefix.symbol n ((a+n-2)%n) ∧
    Prefix.symbol n (plus n X) = Prefix.symbol n ((a+2)%n) := by
  obtain ⟨l,r⟩ := shifted hn ho ha
  exact ⟨raw_eq ho (Nat.mod_lt _ ho.pos) (Nat.mod_lt _ ho.pos) l,
    raw_eq ho (Nat.mod_lt _ ho.pos) (Nat.mod_lt _ ho.pos) r⟩

/-- 布尔值决定是否进入后端，自然数记录实际需要的符号次数。 -/
def screen (n X : ℕ) : Bool × ℕ :=
  let u := Prefix.symbol n (minus n X)
  if u = 0 then (false,1) else
    let v := Prefix.symbol n (plus n X)
    (decide (u*v = -1),2)

theorem agree {u v : ℤ} (hn : 2 < n) (hu : u=0 ∨ u=1 ∨ u= -1) (hv : v=0 ∨ v=1 ∨ v= -1) :
    (if u=0 then ((false,1) : Bool × ℕ) else (decide (u*v = -1),2)).1 =
      (if (↑u : ZMod n) = 0 then false else
        if (↑v : ZMod n) = 0 then false else decide ((↑u : ZMod n)*↑v ≠ 1)) := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have ne : (-1 : ZMod n) ≠ 1 := by
    intro eq
    have h : ((2:ℕ):ZMod n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -eq
    exact Nat.not_dvd_of_pos_of_lt (by decide) hn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> norm_num [ne]

theorem screen_eq (hn : 2 < n) (ho : Odd n) (lo : 0<a) (lt : a<n)
    (ha : X ≡ a*radix n [MOD n]) :
    (screen n X).1 = gate n a ∧ (screen n X).2 ≤ 2 := by
  obtain ⟨l,r⟩ := signs hn ho ha
  constructor
  · rw [gate,ite_eq_left (And.intro lo lt)]
    simp only [screen,l,r]
    have h (t : ℕ) : Prefix.symbol n (t%n)=0 ∨ Prefix.symbol n (t%n)=1 ∨
        Prefix.symbol n (t%n)= -1 := by
      rw [Prefix.correct (Nat.odd_iff.mp ho) (Nat.mod_lt _ ho.pos).le]
      exact jacobiSym.trichotomy _ _
    exact agree hn (h _) (h _)
  · simp only [screen]
    split <;> simp

theorem exact_word (hn : 2 < n) (ho : Odd n) (lo : 0<a) (lt : a<n)
    (ha : X ≡ a*radix n [MOD n]) :
    ((screen n X).1 && Duo.check n a) = Duo.check n a := by
  rw [(screen_eq hn ho lo lt ha).1]
  exact preserves _ _

end BitRace.Replay.Composite.DuoStop

import tools.e3.DuoLive

/-! 同一字过原双符号门并触发新门的第一次短路。非零移位给出整数合成证据。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}

theorem zero_iff (hn : Odd n) (lt : x < n) :
    Prefix.symbol n x = 0 ↔ ¬ x.Coprime n := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  rw [Prefix.correct (Nat.odd_iff.mp hn) lt.le,jacobiSym.eq_zero_iff_not_coprime,
    Int.gcd_natCast_natCast,Nat.Coprime]

theorem integer (hn : Odd n) (lo : 0 < x) (lt : x < n)
    (hit : Prefix.symbol n x = 0) : ¬ n.Prime := by
  intro hp
  exact (zero_iff hn lt).mp hit
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lo lt)).symm

theorem rejected (hn : Odd n) (gt : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : p ∣ n) (hp : 1 < p) (eq : a ≡ 2 [MOD p]) (ne : a ≠ 2) :
    0 < (a+n-2)%n ∧ Prefix.symbol n ((a+n-2)%n) = 0 ∧
    Duo.openWord n a = true ∧ gate n a = false := by
  have pos := hn.pos
  have nz : 0 < (a+n-2)%n := by
    by_cases h : 2 < a
    · rw [show a+n-2=a-2+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a-2<n)]
      omega
    rw [Nat.mod_eq_of_lt (by omega : a+n-2<n)]
    omega
  have e : a+n ≡ 2 [MOD p] := by
    simpa only [add_zero] using eq.add (Nat.modEq_zero_iff_dvd.mpr dv)
  have dx : p ∣ (a+n-2)%n := ((Nat.mod_modEq _ n).dvd_iff dv).mpr
    ((Nat.modEq_iff_dvd' (by omega : 2 ≤ a+n)).mp e.symm)
  have hit : Prefix.symbol n ((a+n-2)%n) = 0 :=
    (zero_iff hn (Nat.mod_lt _ pos)).mpr fun hc => hp.ne' (Nat.eq_one_of_dvd_coprimes hc dx dv)
  let : NeZero n := ⟨pos.ne'⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨nz,hit,?_,?_⟩
  · simp only [Duo.openWord,dite_eq_left pos,decide_eq_true_eq,Duo.sign,hit,Int.cast_zero,zero_mul]
    exact ⟨ha,lt,zero_ne_one⟩
  · simp only [gate,ite_eq_left (And.intro ha lt),lower,hit,Int.cast_zero,ite_true]

structure Witness (n p M i : ℕ) (z : Bits) : Prop where
  late : Late M n i z
  modp : value n z ≡ 2 [MOD p]
  different : value n z ≠ 2
  limited : Narrow n (Marked.base z)
  positive : 0 < (value n z+n-2)%n
  first : Prefix.symbol n ((value n z+n-2)%n) = 0
  old : Duo.openWord n (value n z) = true
  stop : gate n (value n z) = false

theorem family (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) :
    ∃ n p m, b ≤ n.size ∧ x.Coprime n ∧ x ∣ n-1 ∧ Trap n p m ∧
      ∀ i < 8, ∃ z, Witness n p M i z := by
  obtain ⟨n,p,v,sz,h,big,odd,size,lift⟩ :=
    constructWith (Nat.mul_pos hx (Nat.factorial_pos 1024))
      (fun _ lo hi => (Nat.dvd_factorial lo hi).trans (dvd_mul_left _ _)) (M+b) bound
  have a : Prepared n p (x*Nat.factorial 1024) v := ⟨h,big,odd,size,lift⟩
  refine ⟨n,p,_,by omega,Nat.Coprime.of_dvd_left (dvd_mul_right _ _) h.wheel,
    (dvd_mul_right _ _).trans h.residue,h,fun i hi => ?_⟩
  obtain ⟨z,late,eq,ne,lim⟩ := a.live hm (by omega) hi
  have gt := Nat.le_of_dvd h.odd.pos h.dv
  obtain ⟨pos,hit,old,stop⟩ :=
    rejected h.odd (by omega) late.bad.pos late.bad.lt h.dv h.prime.one_lt eq ne
  exact ⟨z,late,eq,ne,lim,pos,hit,old,stop⟩

theorem selected (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) (f : Octant.Target 16384) :
    ∃ n p m z, b ≤ n.size ∧ x.Coprime n ∧ Trap n p m ∧ Witness n p M (target f n) z ∧
      Octant.pick f n z = true ∧ Frame.Factor.Half.rest n 3 < Frame.Factor.Half.root n 3 ∧
      Duo.check n (value n z) = false := by
  obtain ⟨n,p,m,sz,u,_,h,all⟩ := family hm b hx
  obtain ⟨z,w⟩ := all (target f n) (f (EF.Criterion.MulDigit.digit 16384 n)).isLt
  exact ⟨n,p,m,z,sz,u,h,w,pick w.late,h.fit,Bool.eq_false_iff.mpr (fun e => h.comp (Duo.sound e))⟩

end BitRace.Replay.Composite.DuoStop

import RaceDuoBarrier

/-! 到达两道总检验之后的无界合数族。只证明可达，不强制后端存表。 -/
namespace BitRace.PlusTrace.Duo

theorem traceTwo {R : Type} [CommRing R] (j : ℕ) : pair (2:R) j=(2,2) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [pair]
    split
    · rfl
    · rw [ih (j/2) (by omega)]
      dsimp only
      split <;> apply Prod.ext <;> dsimp <;> ring

def delayed (n : ℕ) : Prop :=
  ¬ n.Prime ∧ n%2=1 ∧ openWord n 2=true ∧
  EuclidStrip.binary (2:ZMod n) (n-1)=1 ∧ (pair (2:ZMod n) (n+1)).1=2 ∧ choose n 2=false

theorem unbounded (L : ℕ) : ∃ n : ℕ, L<n.size ∧ 36 ≤ n.size ∧ delayed n := by
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (max L 36+1)
  have hh : 5 ≤ r := by omega
  have hx : 32 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) hh
  have hd : 3 ∣ 2^r+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (2:ZMod 3) = -1 by decide,(hp.odd_of_ne_two (by omega)).neg_one_pow,neg_add_cancel]
  obtain ⟨q,hq⟩ := hd
  let n := (2^r-1)*q
  have he : (2^r)^2 = 3*n+1 := by
    unfold n
    rw [← mul_assoc,mul_comm 3 _,mul_assoc,← hq]
    have := Nat.sub_add_cancel (by omega : 1≤2^r)
    nlinarith
  have hn : 2^r ≤ n := by nlinarith
  have hs : r<n.size := Nat.lt_size.mpr hn
  have ho : n%2=1 := by
    have h : 2 ∣ (2^r)^2 := dvd_pow (dvd_pow_self 2 (by omega : r≠0)) (by decide)
    omega
  have hc : ¬n.Prime := Nat.not_prime_mul (by omega) (by omega)
  have hl : 2*r ∣ n-1 := by
    let : Fact r.Prime := ⟨hp⟩
    have h₃ : (3:ZMod r)≠0 := by
      rw [← Nat.cast_ofNat (R := ZMod r) (n:=3),Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<r)
    have ht : (2:ZMod r)^r=2 := ZMod.pow_card _
    have hu : ((2:ZMod r)^r)^2=3*(n:ZMod r)+1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod r) he
    rw [ht] at hu
    have hv : (1:ZMod r)=n := by
      apply mul_left_cancel₀ h₃
      linear_combination hu
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ r from by
      have := hp.eq_two_or_odd;omega)).mul_dvd_of_dvd_of_dvd (by omega)
    apply (Nat.modEq_iff_dvd' (by omega : 1≤n)).mp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa)
  have hm : (2:ZMod n)^(2*r)=1 := by
    rw [mul_comm,pow_mul]
    have h : ((2:ZMod n)^r)^2=3*(n:ZMod n)+1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod n) he
    simpa using h
  refine ⟨n,by omega,by omega,hc,ho,?_,?_,congrArg Prod.fst (traceTwo _),?_⟩
  · have h : 0<n := by omega
    let : NeZero n := ⟨h.ne'⟩
    unfold openWord
    split
    · apply decide_eq_true
      unfold sign
      refine ⟨by omega,by omega,?_⟩
      rw [show 2+n-2=n by omega,Nat.mod_self,Prefix.correct ho (by omega),Int.ofNat_zero,
        jacobiSym.zero_left (by omega),Int.cast_zero,zero_mul]
      intro heq
      have h₁ : ((1:ℕ):ZMod n) = 0 := by rw [Nat.cast_one,heq]
      have := Nat.le_of_dvd (by decide : 0<1) ((ZMod.natCast_eq_zero_iff _ _).mp h₁)
      omega
    · omega
  · obtain ⟨k,hk⟩ := hl
    rw [EuclidStrip.binary_eq,hk,pow_mul,hm,one_pow]
  · exact Bool.eq_false_iff.mpr fun h => hc (safe h)

open Replay

/-- 每个长度阈值之后都有完整的合数拒绝叶。若此叶也展开整表，则违反核验时限。 -/
theorem delayedLeaf {S : Type} (P : Plan S) (spec : ∀ n, Uniform n (P.tree n)) (L : ℕ) :
    ∃ n : ℕ, L<n.size ∧ delayed n ∧ ∃ z ∈ (P.tree n).leaves,
      read z=2 ∧ (P.tree n).accept z=false ∧
      (side (height n.size) ≤ (Batch.Profile.stats P n z).peak →
        CM.V n.size < (P.tree n).time z + 1) := by
  obtain ⟨n,hs,hb,hd⟩ := unbounded (max L 192)
  have hw : 2 < 2^width n :=
    Nat.pow_lt_pow_right (by decide : 1<2) (by unfold width;omega : 1<width n)
  obtain ⟨z,hz,he⟩ := encode hw
  have hl := ((spec n).len z).mpr hz
  refine ⟨n,by omega,hd,z,hl,he,?_,?_⟩
  · rw [(spec n).yes _ hl,he];exact hd.2.2.2.2.2
  · intro hh
    apply (overLimit (p:=n) (t:=P.tree n) (z:=z) (by omega) ?_).1
    apply le_trans _ (Batch.Profile.charged P n z)
    unfold Batch.Profile.charge
    omega

end BitRace.PlusTrace.Duo

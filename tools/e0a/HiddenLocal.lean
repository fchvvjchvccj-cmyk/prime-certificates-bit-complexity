import HiddenBridge

namespace BitRace.Hidden

variable {K : Type*} [Field K]

theorem mapTrace {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (m : ℕ) :
    f (D x m) = D (f x) m ∧ f (W x m) = W (f x) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [D,W,map_ofNat]
  | one => simp [D,W]
  | more k ih jh => simp only [D,W,map_sub,map_mul,ih.1,ih.2,jh.1,jh.2]; trivial

theorem fromScalar {p s k : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (t : K) (stable : t^p=t) (odd : (-1:K) ≠ 1) (nz : ((2*k+1:ℕ):K) ≠ 0)
    (test : W (D t (2^s)) k=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧ (2^(s+1)*e ∣ p-1 ∨ 2^(s+1)*e ∣ p+1) := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < (2:ℕ))
  have h2 : (2:K) ≠ 0 := by intro h; exact odd (by linear_combination -h)
  let x := (t+b)/2
  let v := (t-b)/2
  have eq : x+v=t := by unfold x v; field_simp; ring
  have unit : x*v=1 := by unfold x v; field_simp; linear_combination -hb
  rw [← eq] at stable test
  obtain ⟨e,ee,ec,d⟩ := traceOrder unit odd nz test
  exact ⟨e,ee,ec,d ▸ sign unit stable⟩

theorem allPrimes {n p s k : ℕ} (pr : p.Prime) (pn : p ∣ n)
    (split : n+1=2^(s+1)*(2*k+1)) (t : ZMod n) (test : W (D t (2^s)) k=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧ (2^(s+1)*e ∣ p-1 ∨ 2^(s+1)*e ∣ p+1) := by
  have : Fact p.Prime := ⟨pr⟩
  let L := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom pn (ZMod p)
  let g := algebraMap (ZMod p) L
  have h : ((n:ℕ):L)=0 := (CharP.cast_eq_zero_iff L p n).mpr pn
  have split' := congrArg (fun m : ℕ => (m:L)) split
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,h,zero_add] at split'
  have odd : (-1:L) ≠ 1 := by
    intro e
    have e2 : (2:L) = 0 := by linear_combination -e
    rw [e2,zero_pow (by omega),zero_mul] at split'
    exact one_ne_zero split'
  have nz : ((2*k+1:ℕ):L) ≠ 0 := by
    push_cast
    intro z
    rw [z,mul_zero] at split'
    exact one_ne_zero split'
  apply fromScalar (g (f t)) _ odd nz
  · have ht := congrArg (g.comp f) test
    rw [(mapTrace _ _ _).2,(mapTrace _ _ _).1,map_zero] at ht
    exact ht
  · rw [← map_pow,ZMod.pow_card]

end BitRace.Hidden

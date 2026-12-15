import BitRace.Replay.StretchPrimes
import BitRace.Replay.StretchCounter
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! The signed factors behind the affine stream. Their leading coefficients
are units over every odd input, including composite and nonsquarefree ones.
They have degree exactly nine, not merely at most nine. -/
namespace BitRace.PowerClass.Stretch.Nineteen
open Polynomial

variable {n D : ℕ}

noncomputable def unpack (n D : ℕ) (f : Vector) : (ZMod n)[X] :=
  ∑ i : Slot, C ((f i : ZMod n) - shift D) * X^i.val

theorem unpack_top (f : Vector) (top_value : f 9 = shift D + 2) :
    (unpack n D f).coeff 9 = (↑(2:ℕ) : ZMod n) := by
  rw [unpack,finsetSum_coeff,Finset.sum_eq_single (9:Slot)]
  · rw [coeff_C_mul_X_pow,ite_eq_left (by decide),top_value,Nat.cast_add,add_sub_cancel_left]
  · intro i _ ne
    have val : 9 ≠ i.val := by
      intro h
      exact ne (ZMod.val_injective _ (h.symm.trans (by decide)))
    rw [coeff_C_mul_X_pow,ite_eq_right val]
  · simp

theorem unpack_len (f : Vector) (high : ∀ i : Slot, 9 < i.val → f i = shift D) :
    (unpack n D f).natDegree ≤ 9 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rcases le_or_gt i.val 9 with h|h
  · exact (natDegree_C_mul_X_pow_le _ _).trans h
  · rw [high i h,sub_self,map_zero,zero_mul,natDegree_zero]
    exact Nat.zero_le _

theorem leading [Nontrivial (ZMod n)] (odd : Odd n) (f : Vector)
    (high : ∀ i : Slot, 9 < i.val → f i = shift D) (last : f 9 = shift D + 2) :
    (unpack n D f).natDegree = 9 ∧
      (unpack n D f).leadingCoeff = (↑(2:ℕ) : ZMod n) ∧
      IsUnit (unpack n D f).leadingCoeff := by
  have unit := (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr odd)
  have lastval := unpack_top (n:=n) f last
  have degree := natDegree_eq_of_le_of_coeff_ne_zero (unpack_len (n:=n) f high)
    (by rw [lastval]; exact unit.ne_zero)
  refine ⟨degree,?_⟩
  rw [leadingCoeff,degree,lastval]
  exact ⟨rfl,unit⟩

theorem tails_both (D : ℕ) (i : Slot) (gt : 9 < i.val) :
    left D i = shift D ∧ right D i = shift D := by
  obtain ⟨x,y,z,w⟩ := tails i gt
  simp only [left,right,shift,x,y,z,w,and_self]

theorem projective_heads (odd : Odd n) (res : n%19=4) (D : ℕ) :
    let f := unpack n D (left D)
    let g := unpack n D (right D)
    f.natDegree = 9 ∧ g.natDegree = 9 ∧
    f.natDegree + g.natDegree = Nat.totient 19 ∧
    IsUnit f.leadingCoeff ∧ IsUnit g.leadingCoeff ∧
    Nat.gcd f.natDegree (Nat.totient 19) ∣ orderOf (n : Slot) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have l := leading odd (left D) (fun i h => (tails_both D i h).1) (top D).1
  have r := leading odd (right D) (fun i h => (tails_both D i h).2) (top D).2
  refine ⟨l.1,r.1,?_,l.2.2,r.2.2,?_⟩
  · rw [l.1,r.1,Nat.totient_prime (by decide : Nat.Prime 19)]
  · rw [l.1,Nat.totient_prime (by decide : Nat.Prime 19),four_order res]
    decide

end BitRace.PowerClass.Stretch.Nineteen

/-! A polynomial identity over every commutative ring, hence also over
polynomials whose coefficient ring has zero divisors. There are no roots
of unity or field extensions hidden in the construction. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Gauss

variable {R : Type} [CommRing R]

def A (z : R) := -2-z+4*z^2-3*z^3-5*z^4+5*z^5+3*z^6-4*z^7+z^8+2*z^9
def B (z : R) := -z+z^3-z^4-z^5+z^6-z^8

set_option maxHeartbeats 1000000 in
theorem gauss (z : R) : (A z)^2+19*(B z)^2 = 4*∑ i ∈ Finset.range 19, z^i := by
  simp only [A,B,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  ring

theorem product (z t : R) (hit : t^2+19=0) :
    (A z + t*B z)*(A z - t*B z) = 4*∑ i ∈ Finset.range 19, z^i := by
  rw [← gauss,← sq_sub_sq,mul_pow,eq_neg_of_add_eq_zero_left hit]
  ring

theorem first_ten {W : Type} [AddCommMonoid W] (F : Slot → W)
    (last : ∀ i, 9 < i.val → F i = 0) :
    ∑ i, F i = F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 +
      (F 6 + (F 7 + (F 8 + F 9)))))))) := by
  let head : Finset Slot := {0,1,2,3,4,5,6,7,8,9}
  have fits : ∀ i : Slot, i ∉ head → 9 < i.val := by unfold head;decide +kernel
  rw [← Finset.sum_subset (Finset.subset_univ head) (fun i _ h => last i (fits i h))]
  unfold head
  repeat rw [Finset.sum_insert]
  all_goals try decide +kernel
  rw [Finset.sum_singleton]

end BitRace.PowerClass.Stretch.Nineteen.Gauss

/-! Evaluate the two small tables as signed degree-nine factors. Work in
a generic ring to keep the proof independent of a particular modulus. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Gauss

variable {R : Type} [CommRing R]

def decode (f g : Vector) (z t : R) : R :=
  ∑ i : Slot, (((f i):R)+((g i):R)*t-(7+38*t))*z^i.val

set_option maxHeartbeats 1000000 in
theorem first (z t : R) : decode a b z t = A z + (2+38*t)*B z := by
  unfold decode
  rw [first_ten]
  · change (((((5:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^0) +
      ((((((4:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^1) +
      ((((((11:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^2) +
      ((((((6:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^3) +
      ((((((0:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^4) +
      ((((((10:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^5) +
      ((((((12:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^6) +
      ((((((3:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^7) +
      ((((((6:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^8) +
      ((((((9:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^9)))))))))) = _
    unfold A B
    ring
  · intro i h
    obtain ⟨xa,xb,xc,xd⟩ := tails i h
    rw [xa,xb]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
theorem second (z t : R) : decode c d z t = A z - (2+38*t)*B z := by
  unfold decode
  rw [first_ten]
  · change (((((5:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^0) +
      ((((((8:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^1) +
      ((((((11:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^2) +
      ((((((2:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^3) +
      ((((((4:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^4) +
      ((((((14:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^5) +
      ((((((8:ℕ):R)+((0:ℕ):R)*t)-(7+38*t))*z^6) +
      ((((((3:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^7) +
      ((((((10:ℕ):R)+((76:ℕ):R)*t)-(7+38*t))*z^8) +
      ((((((9:ℕ):R)+((38:ℕ):R)*t)-(7+38*t))*z^9)))))))))) = _
    unfold A B
    ring
  · intro i h
    obtain ⟨xa,xb,xc,xd⟩ := tails i h
    rw [xc,xd]
    push_cast
    ring

end BitRace.PowerClass.Stretch.Nineteen.Gauss

/-! The affine comparator really returns a factorization up to scale four,
even on composite inputs satisfying the test. Scale two is a unit on both
sides. The only finite-control work is the previously charged scan. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Gauss
open Polynomial

variable {n D : ℕ}

theorem eval_table (n D : ℕ) (f g : Vector) :
    unpack n D (fun i => f i+g i*D) =
      decode f g (X : (ZMod n)[X]) (D : (ZMod n)[X]) := by
  unfold unpack decode
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [_root_.map_sub,_root_.map_natCast,_root_.map_natCast]
  simp only [shift,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem cast_hit (hit : n ∣ norm D) :
    (2+38*(D : (ZMod n)[X]))^2 + 19 = 0 := by
  have z := (ZMod.natCast_eq_zero_iff (norm D) n).mpr hit
  have eq := congrArg (C : ZMod n →+* (ZMod n)[X]) z
  rw [_root_.map_zero,_root_.map_natCast] at eq
  simpa only [norm,root,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using eq

theorem factorization (hit : n ∣ norm D) :
    unpack n D (left D) * unpack n D (right D) =
      4 * cyclotomic 19 (ZMod n) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  unfold left right
  rw [eval_table,eval_table,first,second,cyclotomic_prime]
  exact product X _ (cast_hit hit)

theorem certificate (odd : Odd n) (res : n%19 = 4) (i : Slot)
    (ok : ∀ k, cyclic (left D) (right D) k % n = cyclic (left D) (right D) i % n) :
    let f := unpack n D (left D)
    let g := unpack n D (right D)
    f*g = 4 * cyclotomic 19 (ZMod n) ∧
    f.natDegree + g.natDegree = Nat.totient 19 ∧
    IsUnit f.leadingCoeff ∧ IsUnit g.leadingCoeff ∧
    Nat.gcd f.natDegree (Nat.totient 19) ∣ orderOf (n : Slot) :=
  ⟨factorization ((criterion D n i).mp ok),(projective_heads odd res D).2.2⟩

end BitRace.PowerClass.Stretch.Nineteen.Gauss

/-! A positive local flag carries a degree-nine certificate with explicit
leading units. The two samples use the same selector and batch clock; the
saved sample itself is not identified with its Montgomery decoding. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux
open Polynomial

variable {K J n x : ℕ} {j : Slot}

theorem vote_same (fit : n < (2^K)^J) (x y : ℕ) (i j : Slot) :
    inspect K J n x i = inspect K J n y j := by
  have pair : Pair.rejectBit K J n x i = Pair.rejectBit K J n y j := by
    apply Bool.eq_iff_iff.mpr
    rw [Pair.rejects_iff,Pair.rejects_iff]
  have check : reported K J n x i = reported K J n y j := by
    apply Bool.eq_iff_iff.mpr
    rw [reports_iff fit,reports_iff fit]
  rw [inspect,inspect,pair,check]

theorem scheduled (pos : 0 < J) (fit : n < (2^K)^J) (x : ℕ) :
    ready (build (load K) initial J n x).1 = true ↔
      0 < extract K J n ∧ (which K n=true ∨ n%19=4) := by
  rw [resolved pos]
  cases h : which K n with
  | false =>
    change activate (build (feeder K) beginState J n x).1 = true ↔ _
    rw [active_iff fit]
    simp
  | true =>
    change Pair.ready (build (Pair.load K) beginState J n x).1 = true ↔ _
    rw [Pair.live]
    simp

theorem same_charge (pos : 0 < J) (fit : n < (2^K)^J) (u m x y : ℕ) :
    ticks u m K J n x = ticks u m K J n y := by
  have same : ready (build (load K) initial J n x).1 =
      ready (build (load K) initial J n y).1 :=
    Bool.eq_iff_iff.mpr ((scheduled pos fit x).trans (scheduled pos fit y).symm)
  rw [ticks,ticks,same]

theorem evidence (fit : n < (2^K)^J) (odd : Odd n) (hit : inspect K J n x j = .restricted) :
    let D := extract K J n
    let f := unpack n D (left D)
    let g := unpack n D (right D)
    (∀ i, left D i ≤ 2*shift D ∧ right D i ≤ 2*shift D) ∧
    f.natDegree=9 ∧ g.natDegree=9 ∧
    f*g = 4 * cyclotomic 19 (ZMod n) ∧
    f.natDegree + g.natDegree = Nat.totient 19 ∧
    IsUnit f.leadingCoeff ∧ IsUnit g.leadingCoeff ∧
    Nat.gcd f.natDegree (Nat.totient 19) ∣ orderOf (n : Slot) := by
  have ok : reported K J n x j = true := by
    rw [inspect] at hit
    split at hit
    · split at hit <;> contradiction
    · split at hit
      · assumption
      · contradiction
  obtain ⟨⟨_,res⟩,dvd⟩ := (reports_iff fit).mp ok
  have all := projective_heads odd res (extract K J n)
  exact ⟨shifted _,all.1,all.2.1,Gauss.factorization dvd,all.2.2⟩

end BitRace.PowerClass.Stretch.Nineteen.Mux

/-! Monic witnesses for the degree cut. Multiplying by the inverse of
two is a statement about decoded values. No stack inversion, nonuniform
factor choice or coefficient-field assumption is part of the controller. -/
namespace BitRace.PowerClass.Stretch.Nineteen
open Polynomial

variable {n D : ℕ}

def half (n : ℕ) : ZMod n := ((n+1)/2 : ℕ)

theorem half_value (odd : Odd n) : half n * (↑(2:ℕ) : ZMod n) = 1 := by
  have exact_div : (n+1)/2 * 2 = n+1 := by
    obtain ⟨r,e⟩ := odd
    omega
  rw [half,← Nat.cast_mul,exact_div,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]

noncomputable def normalize (n D : ℕ) (f : Vector) : (ZMod n)[X] :=
  C (half n) * unpack n D f

theorem normalized_head (odd : Odd n) (f : Vector)
    (len : (unpack n D f).natDegree = 9) (top_value : f 9 = shift D + 2) :
    (normalize n D f).Monic ∧ (normalize n D f).natDegree = 9 := by
  have lead : (unpack n D f).leadingCoeff = (↑(2:ℕ) : ZMod n) := by
    rw [leadingCoeff,len,unpack_top f top_value]
  have hu : (↑(2:ℕ) : ZMod n) * half n = 1 := (mul_comm _ _).trans (half_value odd)
  unfold normalize
  refine ⟨monic_C_mul_of_mul_leadingCoeff_eq_one ?_,?_⟩
  · rw [lead,half_value odd]
  · rw [natDegree_C_mul_eq_of_mul_eq_one hu,len]

theorem normalize_pair (odd : Odd n) {x y : (ZMod n)[X]}
    (prod : x*y = 4*cyclotomic 19 (ZMod n)) :
    (C (half n)*x) * (C (half n)*y) = cyclotomic 19 (ZMod n) := by
  have ht : C (half n) * (2 : (ZMod n)[X]) = 1 := by
    have z := congrArg (C : ZMod n →+* (ZMod n)[X]) (half_value odd)
    rw [_root_.map_mul,_root_.map_natCast,_root_.map_one] at z
    simpa only [Nat.cast_ofNat] using z
  calc
    _ = (C (half n)*C (half n)) * (x*y) := by ring
    _ = (C (half n)*2)^2 * cyclotomic 19 (ZMod n) := by rw [prod]; ring
    _ = cyclotomic 19 (ZMod n) := by rw [ht,one_pow,one_mul]

theorem Mux.degree_cut {K J x : ℕ} {j : Slot} (fit : n < (2^K)^J) (odd : Odd n)
    (hit : Mux.inspect K J n x j = .restricted) :
    let m := extract K J n
    let l := normalize n m (left m)
    let r := normalize n m (right m)
    (l.Monic ∧ r.Monic ∧ l*r = cyclotomic 19 (ZMod n)) ∧
      Nat.gcd l.natDegree (Nat.totient 19) ∣ orderOf (n : Slot) ∧
      l.natDegree=9 ∧ r.natDegree=9 := by
  obtain ⟨_,ld,rd,prod,_,_,_,div⟩ := Mux.evidence fit odd hit
  have l := normalized_head odd _ ld (top _).1
  have r := normalized_head odd _ rd (top _).2
  refine ⟨⟨l.1,r.1,normalize_pair odd prod⟩,?_,l.2,r.2⟩
  rw [l.2,← ld]
  exact div

theorem Mux.local_pass {K J x : ℕ} {j : Slot} (fit : n < (2^K)^J)
    (hit : Mux.inspect K J n x j = .restricted) :
    let m := extract K J n
    1 < n ∧ n.Coprime 19 ∧ vote n (left m) (right m) j = true := by
  have ok : reported K J n x j = true := by
    rw [Mux.inspect] at hit
    split at hit
    · split at hit <;> contradiction
    · split at hit
      · assumption
      · contradiction
  obtain ⟨⟨_,res⟩,dvd⟩ := (reports_iff fit).mp ok
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,res]
    decide
  · rw [vote,decide_eq_true_eq,criterion]
    exact dvd

end BitRace.PowerClass.Stretch.Nineteen

/-! The public flag and the exact overhead depend only on the modulus.
The continuation still runs on the original sample. In particular the
composite deadline is strict, unlike the non-strict prime cap. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Mux
open Replay

variable {K J n x : ℕ} {j : Slot} {S T : Type}
  {A : Adapter Slot K (5*K+1) (19*(3*K+1)+K+2)}
  {B : Batch K (19*(3*K+1)+K+2) (5*K+1) (Unit ⊕ S) T}

def flag (K J n : ℕ) := inspect K J n 0 0

def fee (K J n : ℕ) := ticks (5*K+1) (19*(3*K+1)+K+2) K J n 0

def total (K J n t : ℕ) := fee K J n + if flag K J n = .reject then 0 else t

def space (K J n : ℕ) := 16*n.size^2/25 - fee K J n

theorem aligned (pos : 0 < J) (fit : n < (2^K)^J) (x t : ℕ) (j : Slot) :
    spent (5*K+1) (19*(3*K+1)+K+2) K J n x j t = total K J n t := by
  rw [spent,vote_same fit x 0 j 0,same_charge pos fit _ _ x 0]
  rfl

theorem idle_discount (pos : 0 < J) (fit : n < (2^K)^J)
    (skip : ¬ (0 < extract K J n ∧ (which K n = true ∨ n%19=4))) :
    fee K J n + batchCost (19*(3*K+1)+K+2) (J+(J+2)) = nineteen K J := by
  have idle := mt (scheduled pos fit 0).mp skip
  unfold fee ticks charge nineteen roundCost
  rw [ite_eq_right idle]
  omega

theorem reserve (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K) :
    fee K J n + (5*nineteen K J + (3*n.size^2)/200) ≤ 16*n.size^2/25 :=
  six_with_fuel hk hb width _ le_rfl

theorem space_lower (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K) :
    5*nineteen K J + (3*n.size^2)/200 ≤ space K J n := by
  have h := reserve hk hb width
  unfold space
  omega

theorem on_prime (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K)
    (prime : n.Prime) (t : ℕ) :
    total K J n t ≤ 16*n.size^2/25 ↔ t ≤ space K J n := by
  have large := lt_of_lt_of_le (by decide : 152 < (2:ℕ)^8)
    (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ K))
  have live : flag K J n ≠ .reject := fun h => reject_safe (x:=0) (j:=0) (J:=J) large h prime
  have h := reserve hk hb width
  rw [total,ite_eq_right live,space]
  omega

theorem before_deadline (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (width : J=(n.size+K+1)/K)
    {H V : ℕ} (external : H + 16*n.size^2/25 < V) (t : ℕ) :
    H + total K J n t < V ↔ (flag K J n ≠ .reject → t < V-H-fee K J n) := by
  have h := reserve hk hb width
  rw [total]
  by_cases stop : flag K J n = .reject
  · rw [ite_eq_left stop]
    exact iff_of_true (by omega) (fun ne => (ne stop).elim)
  · rw [ite_eq_right stop,imp_iff_right stop]
    omega

theorem normal_run (exec : Executes A B j) (go : Bool → S)
    (hk : 0 < K) (big : 152 < 2^K) (odd : Odd n)
    (width : J=(n.size+K+1)/K) (hx : x < 2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {P : S → Cmd S} {t : ℕ} {answer : Bool} {w a b : Bits}
    (r : flag K J n ≠ .reject →
      Runs P (go (hasOrbit (flag K J n))) w (stack (Trim.frame A.raw J n x) a) b
        (timed t (.halt answer))) :
    Runs (stage A B go P) (.inl (.entry (true,none,initial))) w
      (stack (Trim.frame A.raw J n x) a) b
      (timed (total K J n t) (.halt (verdict (flag K J n) answer))) := by
  obtain ⟨pos,fit⟩ := stream_time J n hk odd.pos width
  have agree : inspect K J n x j = flag K J n := vote_same fit x 0 j 0
  rw [← aligned pos fit x t j,← agree]
  refine timed_stage exec go hk big odd width hx src ?_
  rw [agree]
  exact r

end BitRace.PowerClass.Stretch.Nineteen.Mux

/-! Cross-check the two distinct outcomes against the charged interface.
An infinite family of nonprimes incurs the full positive path. Another
family skips the batch altogether but still reaches the continuation. -/
namespace BitRace.PowerClass.Stretch.Nineteen
open Polynomial

theorem Mux.full_charge {K J n x : ℕ} {j : Slot} (pos : 0 < J) (fit : n < (2^K)^J)
    (hit : Mux.inspect K J n x j = .restricted) :
    Mux.fee K J n = nineteen K J := by
  have on : reported K J n x j = true := by
    rw [Mux.inspect] at hit
    split at hit
    · split at hit <;> contradiction
    · split at hit
      · assumption
      · contradiction
  obtain ⟨⟨armed,res⟩,_⟩ := (reports_iff fit).mp on
  have used := (Mux.scheduled pos fit 0).mpr ⟨armed,Or.inr res⟩
  rw [Mux.fee,Mux.ticks,used,charge,ite_eq_left rfl,nineteen,roundCost]
  exact (Nat.add_assoc _ _ _).symm

theorem Check.not_enough (k : ℕ) :
    let n := Check.witness k
    let J := Check.columns k
    let m := extract 16384 J n
    let l := normalize n m (left m)
    let r := normalize n m (right m)
    ¬ n.Prime ∧ Mux.flag 16384 J n = .restricted ∧
      Mux.fee 16384 J n = nineteen 16384 J ∧
      l.Monic ∧ r.Monic ∧ l*r=cyclotomic 19 (ZMod n) ∧
      Nat.gcd l.natDegree (Nat.totient 19) ∣ orderOf (n : Slot) := by
  obtain ⟨pos,fit⟩ := stream_time (K:=16384) _ _ (by decide)
    (Check.odd k).pos (Check.width k)
  have hit := Check.screen k 0 0
  obtain ⟨⟨a,b,c⟩,g,_,_⟩ := Mux.degree_cut fit (Check.odd k) hit
  exact ⟨Check.composite k,hit,Mux.full_charge pos fit hit,a,b,c,g⟩

theorem Blind.discount {K m n J : ℕ} (hk : 0 < K) (h : Blind.Survives K m n J) :
    Mux.flag K J n = .miss ∧
      Mux.fee K J n + batchCost (19*(3*K+1)+K+2) (J+(J+2)) = nineteen K J := by
  obtain ⟨pos,fit⟩ := stream_time J n hk h.odd.pos h.width
  refine ⟨h.missed 0 0,Mux.idle_discount pos fit ?_⟩
  rintro ⟨_,claim|claim⟩
  · rw [Mux.which,h.low] at claim
    exact (by decide +kernel : Mux.pick 1 ≠ true) claim
  · have r := h.res
    omega

end BitRace.PowerClass.Stretch.Nineteen

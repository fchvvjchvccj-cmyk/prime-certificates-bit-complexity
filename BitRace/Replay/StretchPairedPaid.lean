import BitRace.Replay.StretchPairedSlack
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Algebra.GCDMonoid.Finset

/-!
Recover the extra power of two in the slack criterion from the exponent
of the original unit group, without a common local prime. The factorization
of n occurs only in the proof. The witness side must still cover all prime
factors of F. Per-label inputs may carry shorter complete blocks. Producing
the projected inputs from a single original base is not free.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Paid

open Finset ArithmeticFunction

variable {n D F q t r : ℕ}

theorem merge (f : ℕ → ℕ) (S : Finset ℕ) (even : ∀p∈S, 2∣f p) :
    2^(S.card-1) * S.lcm f ∣ S.prod f := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S ne ih =>
    have left := even p (mem_insert_self _ _)
    have tail := fun x (hx : x∈S) => even x (mem_insert_of_mem hx)
    rcases S.eq_empty_or_nonempty with e | ⟨v,hv⟩
    · subst S
      simp
    have pos : 0<S.card := card_pos.mpr ⟨v,hv⟩
    have right : 2 ∣ S.lcm f := (tail v hv).trans (Finset.dvd_lcm hv)
    have pair : 2*Nat.lcm (f p) (S.lcm f) ∣ f p * S.lcm f := by
      calc
        _ ∣ Nat.gcd (f p) (S.lcm f) * Nat.lcm (f p) (S.lcm f) :=
          Nat.mul_dvd_mul_right (Nat.dvd_gcd left right) (Nat.lcm (f p) (S.lcm f))
        _ = f p * S.lcm f := Nat.gcd_mul_lcm (f p) (S.lcm f)
    rw [lcm_insert,lcm_eq_nat_lcm,prod_insert ne,card_insert_of_notMem ne,Nat.add_sub_cancel]
    calc
      _ = 2^(S.card-1) * (2*Nat.lcm (f p) (S.lcm f)) := by
        rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel pos]
      _ ∣ 2^(S.card-1) * (f p * S.lcm f) := Nat.mul_dvd_mul_left _ pair
      _ = f p * (2^(S.card-1) * S.lcm f) := by rw [mul_left_comm]
      _ ∣ _ := Nat.mul_dvd_mul_left _ (ih tail)

theorem index (big : 1<n) (odd : Odd n) :
    2^(n.primeFactors.card-1)*carmichael n ∣ n.totient := by
  let : NeZero n := ⟨by omega⟩
  let f := fun p : ℕ => carmichael (p ^ n.factorization p)
  have localEq (p : ℕ) (h : p∈n.primeFactors) :
      f p=(p^n.factorization p).totient := by
    apply carmichael_pow_of_prime_ne_two _ (Nat.prime_of_mem_primeFactors h)
    intro e
    have d := Nat.dvd_of_mem_primeFactors h
    rw [e] at d
    have := Nat.odd_iff.mp odd
    omega
  have overall : (n.primeFactors.prod f)=n.totient := by
    rw [Nat.multiplicative_factorization Nat.totient (@Nat.totient_mul)
      Nat.totient_one (NeZero.ne n)]
    exact prod_congr rfl localEq
  have even : ∀p∈n.primeFactors, 2∣f p := by
    intro p h
    obtain ⟨pr,d,nn⟩ := Nat.mem_primeFactors.mp h
    rw [localEq p h,Nat.totient_prime_pow pr (pr.factorization_pos_of_dvd nn d)]
    refine dvd_mul_of_dvd_right ?_ _
    have nt : p≠2 := by intro e; rw [e] at d; have := Nat.odd_iff.mp odd; omega
    have := Nat.odd_iff.mp (pr.odd_of_ne_two nt)
    omega
  rw [carmichael_factorization,← overall]
  exact merge f _ even

theorem unitOrder {x : ZMod n} (pos : 0<F) (power : x^F=1) :
    orderOf x ∣ F ∧ orderOf x ∣ carmichael n := by
  refine ⟨orderOf_dvd_of_pow_eq_one power,?_⟩
  obtain ⟨u,hu⟩ := IsUnit.of_pow_eq_one power pos.ne'
  rw [← hu,orderOf_units]
  exact orderOf_dvd_of_pow_eq_one (pow_carmichael u)

theorem fund (big : 1<n) (odd : Odd n) (eq : n-1=D*F) (paid : F∣carmichael n)
    (enough : D^(4*D)≤n-1) : n.Prime := by
  refine Slack.threshold big eq ?_ enough
  rw [mul_comm]
  exact (Nat.mul_dvd_mul_left _ paid).trans (index big odd)

theorem oneBase (big : 1<n) (odd : Odd n) (eq : n-1=D*F) (enough : D^(4*D)≤n-1)
    {x : ZMod n} (top : x^F=1) (nontrivial : ∀q∈F.primeFactors,x^(F/q)≠1) :
    n.Prime := by
  have pos : 0<F := Nat.pos_of_mul_pos_left (a:=D) (by omega)
  have full : orderOf x=F := orderOf_eq_of_pow_and_pow_div_prime top
    (fun q prime dvd => nontrivial q (prime.mem_primeFactors dvd pos.ne'))
  exact fund big odd eq (full ▸ (unitOrder pos top).2) enough

/-- A row may test only a divisor tq of F. The complement r must contain
no more copies of q. Factors of t and r other than q may overlap. -/
theorem visible (pos : 0<F) (pq : 0<q) (eq : F=t*q*r) (cp : q.Coprime r)
    {x : ZMod n} (left : x^t≠1) (right : (x^t)^q=1) :
    ¬Nat.gcd F (carmichael n) ∣ F/q := by
  intro missing
  have block : 0<t*q := Nat.pos_of_mul_pos_right (b:=r) (by omega)
  rw [← pow_mul] at right
  obtain ⟨a,b⟩ := unitOrder block right
  have whole : orderOf x ∣ F := a.trans (by rw [eq]; exact dvd_mul_right _ _)
  have less := (Nat.dvd_gcd whole b).trans missing
  have ratio : F/q=t*r := by rw [eq,mul_right_comm,Nat.mul_div_cancel _ pq]
  rw [ratio] at less
  have w := Nat.dvd_gcd a less
  rw [Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at w
  exact left (orderOf_dvd_iff_pow_eq_one.mp w)

def Rows (n F : ℕ) := ∀q∈F.primeFactors, ∃ t r : ℕ,
  F=t*q*r ∧ q.Coprime r ∧ ∃ x : ZMod n, x^t≠1 ∧ (x^t)^q=1

theorem supported (pos : 0<F) (rows : Rows n F) : F∣carmichael n := by
  by_contra no
  have ne : Nat.gcd F (carmichael n)≠F := by
    intro e
    have d := Nat.gcd_dvd_right F (carmichael n)
    rw [e] at d
    exact no d
  obtain ⟨p,pr,d,miss⟩ := Nat.exists_prime_and_dvd_and_dvd_div (Nat.gcd_dvd_left _ _) ne
  obtain ⟨a,b,eq,cp,x,l,h⟩ := rows p (pr.mem_primeFactors d pos.ne')
  exact visible pos pr.pos eq cp l h miss

theorem blocks (big : 1<n) (odd : Odd n) (eq : n-1=D*F)
    (enough : D^(4*D)≤n-1) (rows : Rows n F) : n.Prime :=
  fund big odd eq (supported (Nat.pos_of_mul_pos_left (a:=D) (by omega)) rows) enough

theorem project (eq : F=t*q*r) (pq : 0<q) {x : ZMod n}
    (top : x^F=1) (miss : x^(F/q)≠1) :
    (x^r)^t≠1 ∧ ((x^r)^t)^q=1 := by
  have ratio : F/q=r*t := by rw [eq,mul_comm _ r,← mul_assoc,Nat.mul_div_cancel _ pq]
  constructor
  · rw [← pow_mul,← ratio]
    exact miss
  rw [← pow_mul x r t,← pow_mul x (r*t) q,show r*t*q=F by rw [eq];ring]
  exact top

theorem control : ¬Nat.Prime 4097 ∧ Nat.primeFactors 4096={2} ∧
    (1:ℕ)*2*2048=4096 ∧ ¬Nat.Coprime 2 2048 ∧
    (-1 : ZMod 4097)^1≠1 ∧ ((-1 : ZMod 4097)^1)^2=1 := by
  have fac : Nat.primeFactors 4096={2} := Nat.primeFactors_prime_pow
    (by decide : (12:ℕ)≠0) Nat.prime_two
  let : Fact ((2:ℕ)<4097) := ⟨by decide⟩
  have composite : ¬Nat.Prime 4097 :=
    Nat.not_prime_mul (by decide : (17:ℕ)≠1) (by decide : (241:ℕ)≠1)
  refine ⟨composite,fac,rfl,?_,?_,?_⟩
  · rw [Nat.coprime_two_left,Nat.odd_iff]
    omega
  · rw [pow_one]
    exact ZMod.neg_one_ne_one
  ring

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Paid

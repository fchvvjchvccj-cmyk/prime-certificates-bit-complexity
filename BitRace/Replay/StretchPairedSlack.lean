import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-!
Arithmetic obstruction to a composite predecessor with small slack.
D is allowed to grow: it need not be dyadic, nor is a fixed wheel used.
The last result assumes the extra factor 2^(r-1) in the totient payment.
It is not justified by F dividing the totient alone. No primality machine
or cost of checking these hypotheses is inferred.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Slack

open Finset

variable {S : Finset ℕ} {A B C D F P n j r t s : ℕ}

def rad (S : Finset ℕ) := ∏ p∈S,p

def rest (S : Finset ℕ) := ∏ p∈S,(p-1)

theorem ordered (S : Finset ℕ) : rest S≤rad S := by
  unfold rest rad
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)

theorem residual (ht : 0<t) (lower : ∀ p∈S,t≤p) :
    t*rad S ≤ t*rest S+S.card*rad S := by
  induction S using Finset.induction_on with
  | empty => simp [rad,rest]
  | @insert p S ne ih =>
    have hp := lower p (mem_insert_self _ _)
    have pay := Nat.mul_le_mul_left p (ih (fun q h => lower q (mem_insert_of_mem h)))
    have gap := Nat.mul_le_mul hp (ordered S)
    have top := congrArg (fun u : ℕ => u*t*rest S) (Nat.sub_add_cancel (by omega : 1≤p))
    rw [show rad (insert p S)=p*rad S from prod_insert (f:=fun p : ℕ => p) ne,
      show rest (insert p S)=(p-1)*rest S from prod_insert (f:=fun p : ℕ => p-1) ne,card_insert_of_notMem ne]
    linarith only [pay,gap,top]

theorem clipped (ne : t∉S) (pos : 0<t) :
    t*rest (insert t S)+rad (insert t S) ≤ t*rad (insert t S) := by
  rw [show rad (insert t S)=t*rad S from prod_insert (f:=fun p : ℕ => p) ne,
    show rest (insert t S)=(t-1)*rest S from prod_insert (f:=fun p : ℕ => p-1) ne]
  have a := Nat.mul_le_mul_left (t*(t-1)) (ordered S)
  have b := congrArg (fun u : ℕ => u*t*rad S) (Nat.sub_add_cancel pos)
  linarith only [a,b]

/-- The correction n-1 matters. The strict comparison uses n>t. -/
theorem price (pd : 0<D) (pb : 0<B) (pp : 0<P) (small : t<n)
    (upper : t*C+P≤t*P) (lower : t*P≤t*C+s*P)
    (balance : (n-1)*j*A*P=n*D*B*C) : t≤D*B*s := by
  have first : j*A<D*B := by
    by_contra! large
    have pay := Nat.mul_le_mul_left ((n-1)*t*P) large
    have room := Nat.mul_lt_mul_of_pos_right small (Nat.mul_pos (Nat.mul_pos pd pb) pp)
    have shift := congrArg (fun u : ℕ => u*t*(D*B*P)) (Nat.sub_add_cancel (by omega : 1≤n))
    linarith only [pay,room,shift,Nat.mul_le_mul_left (n*D*B) upper,
      congrArg (fun z : ℕ => z*t) balance]
  have second : D*B*C≤j*A*P := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n)
    linarith only [Nat.mul_le_mul_right (j*A*P) (Nat.sub_le n 1),balance]
  have floor := Nat.mul_le_mul_right (P*t) (show j*A+1≤D*B from first)
  apply Nat.le_of_mul_le_mul_right _ pp
  linarith only [floor,Nat.mul_le_mul_right t second,Nat.mul_le_mul_left (D*B) lower]

/-- Before loading another prime t, the scaled prefix product bounds t.
Thus one insertion costs at most a square in this arithmetic inequality. -/
theorem span (pd : 0<D) (pb : 0<B) (ab : B≤A) (slots : S.card≤r)
    (proper : ∀ p∈S,1<p ∧ p<n)
    (balance : (n-1)*j*A*rad S=n*D*B*rest S) :
    D*r*(A*rad S) ≤ (D*r*A)^(2^S.card) := by
  induction S using Finset.induction_on_min generalizing A B with
  | empty => simp [rad]
  | insert t S lt ih =>
    have ne : t∉S := fun h => (lt t h).false
    obtain ⟨one,small⟩ := proper t (mem_insert_self _ _)
    have pp : 0<rad (insert t S) :=
      prod_pos (fun p h => Nat.lt_trans Nat.zero_lt_one (proper p h).1)
    have low : ∀ p∈insert t S,t≤p := by
      intro p h
      exact (mem_insert.mp h).elim (fun e => e.ge) (fun m => (lt p m).le)
    have z := price pd pb pp small (clipped ne (by omega)) (residual (by omega) low) balance
    have target : t≤D*r*A := by
      rw [mul_right_comm]
      exact z.trans (Nat.mul_le_mul (Nat.mul_le_mul_left D ab) slots)
    have er : rad (insert t S)=t*rad S := prod_insert (f:=fun p : ℕ => p) ne
    have ec : rest (insert t S)=(t-1)*rest S := prod_insert (f:=fun p : ℕ => p-1) ne
    rw [er,ec] at balance
    rw [er,← mul_assoc A,card_insert_of_notMem ne,pow_succ',pow_mul]
    have next : (n-1)*j*(A*t)*rad S=n*D*(B*(t-1))*rest S := by
      simpa only [mul_assoc] using balance
    have left := ih (A:=A*t) (B:=B*(t-1)) (Nat.mul_pos pb (by omega))
      (Nat.mul_le_mul ab (Nat.sub_le t 1)) ((card_le_card (subset_insert _ _)).trans slots)
      (fun p h => proper p (mem_insert_of_mem h)) next
    refine left.trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc,sq]
    exact Nat.mul_le_mul_left _ target

theorem transfer (big : 1<n) (eq : n-1=D*F) (pay : n.totient=F*j) :
    F∣rest n.primeFactors := by
  have co : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right big.le).mpr (Nat.coprime_one_right _)
  have cf : F.Coprime n := co.symm.of_dvd_left (by rw [eq];exact dvd_mul_left _ _)
  apply cf.dvd_of_dvd_mul_left
  unfold rest
  rw [← Nat.totient_mul_prod_primeFactors,pay,mul_assoc]
  exact dvd_mul_right _ _

theorem base (big : 1<n) (bad : ¬n.Prime) (eq : n-1=D*F) (pay : n.totient=F*j) :
    D*n.primeFactors.card*rad n.primeFactors ≤
      (D*n.primeFactors.card)^(2^n.primeFactors.card) := by
  have pd : 0<D := Nat.pos_of_mul_pos_right (b:=F) (by omega)
  have proper : ∀ p∈n.primeFactors,1<p ∧ p<n := by
    intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    exact ⟨hp.one_lt,lt_of_le_of_ne (Nat.le_of_mem_primeFactors h) (fun e => bad (e ▸ hp))⟩
  have formula : n.totient*rad n.primeFactors=n*rest n.primeFactors :=
    Nat.totient_mul_prod_primeFactors n
  have e : (n-1)*j*1*rad n.primeFactors=n*D*1*rest n.primeFactors := by
    rw [pay] at formula
    rw [eq]
    linarith only [congrArg (fun x : ℕ => D*x) formula]
  simpa only [one_mul,mul_one] using span pd (by decide : 0<1) le_rfl le_rfl proper e

theorem indices (big : 1<n) (bad : ¬n.Prime) (eq : n-1=D*F) (pay : n.totient=F*j) :
    0<j ∧ j<D := by
  have pos := Nat.totient_pos.mpr (show 0<n by omega)
  have lt := lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.totient_lt n big))
    (fun e => bad ((Nat.totient_eq_iff_prime (by omega)).mp e))
  rw [pay] at pos lt
  rw [eq,mul_comm D] at lt
  exact ⟨Nat.pos_of_mul_pos_left pos,Nat.lt_of_mul_lt_mul_left lt⟩

theorem quota (hr : 0<r) (pj : 0<j) (less : j<D) (two : 2^(r-1)∣j) :
    r<D ∧ 2^r<2*D := by
  have h := (Nat.le_of_dvd pj two).trans_lt less
  have a : r-1<2^(r-1) := Nat.lt_two_pow_self
  have e : 2^r=2*2^(r-1) := by rw [← pow_succ',Nat.sub_add_cancel hr]
  omega

theorem size (big : 1<n) (bad : ¬n.Prime) (eq : n-1=D*F) (pay : n.totient=F*j)
    (two : 2^(n.primeFactors.card-1)∣j) : n-1<D^(4*D) := by
  let r := n.primeFactors.card
  have hr : 0<r := card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  obtain ⟨pj,less⟩ := indices big bad eq pay
  obtain ⟨rd,limit⟩ := quota hr pj less two
  have pos : 0<rest n.primeFactors :=
    prod_pos (fun _ h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt)
  have fb := (Nat.le_of_dvd pos (transfer big eq pay)).trans (ordered _)
  have dd : D*r ≤ D^2 := by rw [sq];exact Nat.mul_le_mul_left D rd.le
  calc
    n-1 = D*F := eq
    _ ≤ D*r*rad n.primeFactors := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hr) fb
    _ ≤ (D*r)^(2^r) := base big bad eq pay
    _ ≤ (D^2)^(2^r) := Nat.pow_le_pow_left dd _
    _ < (D^2)^(2*D) := Nat.pow_lt_pow_right (Nat.one_lt_pow (by decide : (2:ℕ)≠0) (by omega : 1<D)) limit
    _ = D^(4*D) := by rw [← pow_mul,← mul_assoc,show (2:ℕ)*2=4 from rfl]

/-- The one-distinct-prime branch includes every nontrivial prime power. -/
theorem oneFactor (big : 1<n) (bad : ¬n.Prime) (eq : n-1=D*F) (pay : n.totient=F*j)
    (one : n.primeFactors.card=1) : n-1<D^2 := by
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have more := (Nat.prime_of_mem_primeFactors
    (by rw [hp];exact mem_singleton_self p : p∈n.primeFactors)).one_lt
  have dv := transfer big eq pay
  rw [hp,rest,prod_singleton] at dv
  have low := Nat.le_of_dvd (by omega : 0<p-1) dv
  have v := base big bad eq pay
  rw [one,hp,rad,prod_singleton,mul_one,pow_one,sq] at v
  have pd : 0<D := Nat.pos_of_mul_pos_right (b:=F) (by omega)
  have lim := Nat.le_of_mul_le_mul_left v pd
  rw [eq,sq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) pd

theorem threshold (big : 1<n) (eq : n-1=D*F)
    (paid : F*2^(n.primeFactors.card-1) ∣ n.totient)
    (enough : D^(4*D)≤n-1) : n.Prime := by
  obtain ⟨k,h⟩ := paid
  rw [mul_assoc] at h
  by_contra bad
  exact enough.not_gt (size big bad eq h (dvd_mul_right _ _))

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Slack

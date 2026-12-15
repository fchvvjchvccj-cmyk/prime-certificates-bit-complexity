import BitRace.Replay.StretchPairedPort

/-!
The predecessor need not always be supported at 2. Keep the top equations.
On the existing wheel, n-1 = 2^k F with F odd and 2^k at most 16 allows
independent odd-label witnesses. There is no assumption that all witnesses
are visible at a fixed local prime. The obstruction uses the original
modulus, Euler deficiency, and the number of distinct prime factors.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.OddWheel

open Finset Turn

variable {n F q k r j : ℕ}

theorem limit (s : Finset ℕ) (away : ∀ p ∈ s, 11 ≤ p) :
    11*(∏ p ∈ s, p) ≤ 11*(∏ p ∈ s, (p-1)) + s.card*(∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    have low := away p (mem_insert_self _ _)
    have step := ih (fun t h => away t (mem_insert_of_mem h))
    have z : (∏ i ∈ s, (i-1)) ≤ ∏ i ∈ s, i := prod_le_prod (fun _ _ => Nat.sub_le _ _)
    have rem := Nat.mul_le_mul low z
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne]
    have a := Nat.mul_le_mul_left p step
    have b := congrArg (fun t => t*(∏ i ∈ s, (i-1))) (Nat.sub_add_cancel (by omega : 1≤p))
    nlinarith only [a,b,rem]

theorem wheel (cp : n.Coprime 210) {p : ℕ} (h : p ∈ n.primeFactors) : 11 ≤ p := by
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
  by_contra! small
  have t : ∀ i : Fin 11, i.val.Prime → i.val ∣ 210 := by decide +kernel
  exact pr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd d (t ⟨p,small⟩ pr))

theorem defect (cp : n.Coprime 210) :
    11*n ≤ 11*n.totient+n.primeFactors.card*n := by
  let Q := n.primeFactors
  have pos : 0 < ∏ p ∈ Q, p := prod_pos (fun _ h => Nat.pos_of_mem_primeFactors h)
  refine Nat.le_of_mul_le_mul_right ?_ pos
  have t := Nat.mul_le_mul_left n (limit Q (fun _ h => wheel cp h))
  have h : n.totient*(∏ p ∈ Q, p) = n*(∏ p ∈ Q, (p-1)) := Nat.totient_mul_prod_primeFactors n
  change 11*n*(∏ p ∈ Q, p) ≤ (11*n.totient+Q.card*n)*(∏ p ∈ Q, p)
  nlinarith only [t,h]

theorem factorTwo (cp : n.Coprime 210) : 2^n.primeFactors.card ∣ n.totient := by
  have t := prod_dvd_prod_of_dvd (s := n.primeFactors) (fun _ => 2) (fun p => p-1) (by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have high := wheel cp h
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    omega)
  rw [prod_const] at t
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact t.trans (dvd_mul_left _ _)

theorem twice (r : ℕ) : 2*r ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    by_cases e : r=0
    · subst r
      decide
    rw [pow_succ]
    omega

theorem gap (top : 2^k ≤ 16) (small : j<2^k) (pos : 0<j) (dv : 2^r ∣ j) :
    r<k ∧ r<11 ∧ 11*j+r*2^k ≤ 11*2^k := by
  have e := (Nat.le_of_dvd pos dv).trans_lt small
  have lt : r<k := lt_of_not_ge (fun le => e.not_ge (Nat.pow_le_pow_right (by decide) le))
  have delta := Nat.le_of_dvd (Nat.sub_pos_of_lt small)
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) dv)
  have h := twice r
  have w := Nat.mul_le_mul_left r top
  exact ⟨lt,by omega,by omega⟩

theorem rule (big : 1<n) (cp : n.Coprime 210) (eq : n-1=2^k*F)
    (odd : Odd F) (top : 2^k ≤ 16) (dvd : F ∣ n.totient) : n.Prime := by
  obtain ⟨j,ej⟩ := dvd
  have pos := Nat.totient_pos.mpr (show 0<n by omega)
  have pj : 0<j := Nat.pos_of_mul_pos_left (a := F) (by rw [← ej];exact pos)
  by_contra bad
  have lt : n.totient < n-1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.totient_lt n big))
    (fun h => bad ((Nat.totient_eq_iff_prime (by omega)).mp h))
  have small : j<2^k := Nat.lt_of_mul_lt_mul_left (a := F) (by
    rw [← ej,mul_comm F,← eq]
    exact lt)
  let r := n.primeFactors.card
  have d : 2^r ∣ F*j := by rw [← ej]; exact factorTwo cp
  have v : 2^r ∣ j := ((Nat.coprime_two_left.mpr odd).pow_left r).dvd_of_dvd_mul_left d
  obtain ⟨_,bound,h⟩ := gap top small pj v
  have lower : 11*n ≤ 11*n.totient+r*n := defect cp
  have height : n=2^k*F+1 := by omega
  have form : 11*(2^k*F+1) ≤ 11*(F*j)+r*(2^k*F+1) := by
    rw [← height,← ej]
    exact lower
  have fee := Nat.mul_le_mul_right F h
  nlinarith only [fee,bound,form]

theorem supported (big : 1<n) (eq : n-1=2^k*F)
    (rows : ∀ q ∈ F.primeFactors, ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1) :
    F ∣ n.totient := by
  have nz : F ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    omega
  let g := Nat.gcd F n.totient
  have left : g ∣ F := Nat.gcd_dvd_left _ _
  have e : g*(F/g)=F := Nat.mul_div_cancel' left
  by_cases h : F/g=1
  · rw [h,mul_one] at e
    have t : g ∣ n.totient := Nat.gcd_dvd_right _ _
    rw [e] at t
    exact t
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd h
  have dq := d.trans (Nat.div_dvd_of_dvd left)
  have short := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd left) d
  rw [Nat.div_div_self left nz] at short
  have whole : Nat.gcd (n-1) n.totient ∣ (n-1)/q := by
    have carry : Nat.gcd (n-1) n.totient ∣ 2^k*g := by
      unfold g
      rw [← Nat.gcd_mul_left,← eq]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))
    refine carry.trans ?_
    rw [eq,Nat.mul_div_assoc _ dq]
    exact Nat.mul_dvd_mul_left _ short
  obtain ⟨a,ha,bad⟩ := rows q (pr.mem_primeFactors dq nz)
  exact (bad (Unified.skip whole big a ha)).elim

def bypass (n : ℕ) := n.Coprime 210 ∧ (n-1)%32 ≠ 0

theorem peel (odd : Odd n) (h : (n-1)%32 ≠ 0) :
    ∃ k F : ℕ, n-1=2^k*F ∧ Odd F ∧ 2^k ≤ 16 := by
  have := Nat.odd_iff.mp odd
  by_cases a : (n-1)%4 ≠ 0
  · exact ⟨1,(n-1)/2,by omega,Nat.odd_iff.mpr (by omega),by decide⟩
  by_cases b : (n-1)%8 ≠ 0
  · exact ⟨2,(n-1)/4,by omega,Nat.odd_iff.mpr (by omega),by decide⟩
  by_cases c : (n-1)%16 ≠ 0
  · exact ⟨3,(n-1)/8,by omega,Nat.odd_iff.mpr (by omega),by decide⟩
  exact ⟨4,(n-1)/16,by omega,Nat.odd_iff.mpr (by omega),by decide⟩

theorem odds (big : 1<n) (odd : Odd n) (h : bypass n)
    (rows : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1) : n.Prime := by
  obtain ⟨k,F,eq,par,top⟩ := peel odd h.2
  apply rule big h.1 eq par top
  apply supported big eq
  intro q hq
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
  have ne : q ≠ 2 := by
    intro z
    rw [z] at d
    have := Nat.odd_iff.mp par
    omega
  have e : q ∣ n-1 := by rw [eq]; exact d.trans (dvd_mul_left _ _)
  exact rows q (mem_erase.mpr ⟨ne,pr.mem_primeFactors e (by omega)⟩)

def gate (n i : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n%2=1 ∧ (v.1^i=1 ∨ v.1^i= -1) ∧ (v.2^i=1 ∨ v.2^i= -1) ∧
    ((n.Coprime 210 ∧ (n-1)%32 ≠ 0) ∨ v.1^i ≠ 1 ∨ v.2^i ≠ 1) ∧
    ((n-1).primeFactors.erase 2).filter (fun q => v.1^((n-1)/q) ≠ 1 ∨ v.2^((n-1)/q) ≠ 1) =
      (n-1).primeFactors.erase 2)

theorem sound {v : ZMod n × ZMod n} (ok : gate n ((n-1)/2) v = true) : n.Prime := by
  rw [gate,decide_eq_true_eq,filter_eq_self] at ok
  obtain ⟨big,h,x,y,c,t⟩ := ok
  have odd := Nat.odd_iff.mpr h
  have a := Relay.signs odd x
  have b := Relay.signs odd y
  have all : ∀ q ∈ (n-1).primeFactors.erase 2,
      ∃ u : ZMod n, u^(n-1)=1 ∧ u^((n-1)/q) ≠ 1 := by
    intro q hq
    rcases t q hq with ne | ne
    · exact ⟨v.1,a,ne⟩
    exact ⟨v.2,b,ne⟩
  rcases c with covered | atTwo
  · exact odds big odd covered all
  apply Unified.secure big
  intro q hq
  by_cases e : q=2
  · subst q
    rcases atTwo with ne | ne
    · exact ⟨v.1,a,ne⟩
    exact ⟨v.2,b,ne⟩
  exact all q (mem_erase.mpr ⟨e,hq⟩)

theorem extendsOld (n : ℕ) (v : ZMod n × ZMod n)
    (old : Relay.gate n ((n-1)/2) v=true) : gate n ((n-1)/2) v=true := by
  rw [← Unified.same,Unified.screen,decide_eq_true_eq] at old
  rw [gate,decide_eq_true_eq]
  exact ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,.inr old.2.2.2.2.1,old.2.2.2.2.2⟩

theorem checks :
    (17-1=2^4*1 ∧ Nat.Coprime 17 210 ∧ Nat.Prime 17) ∧
    (9-1=2^3*1 ∧ ¬ Nat.Coprime 9 210 ∧ ¬ Nat.Prime 9) ∧
    (4097-1=2^12*1 ∧ Nat.Coprime 4097 210 ∧ ¬ Nat.Prime 4097) ∧
    (1 : ℕ).primeFactors = ∅ := by
  refine ⟨by decide +kernel,by decide +kernel,⟨by decide,?_,?_⟩,?_⟩
  · change Nat.gcd 4097 210=1
    rfl
  · intro pr
    have := (Nat.dvd_prime pr).mp (show 17 ∣ 4097 from ⟨241,by decide⟩)
    omega
  simp

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.OddWheel

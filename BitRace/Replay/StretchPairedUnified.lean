import BitRace.Replay.StretchPairedRelay

/-!
The predecessor is fully covered, so a product of selected drops is not
needed. Every top equation makes its base a unit for the ORIGINAL modulus.
The unit group has one common size. A composite modulus therefore has a
single missing label at which every such base fails simultaneously.
This argument uses no generator distribution and no choice of a local
prime factor of the input. It does not apply to a truncated support.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Unified

open Finset Coupled Intake Bank Divide

variable {n N q i : ℕ}

theorem collapse (big : 1 < n) {a : ZMod n} (h : a^(n-1)=1) :
    orderOf a ∣ Nat.gcd (n-1) n.totient := by
  refine Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) ?_
  obtain ⟨x,hx⟩ := IsUnit.of_pow_eq_one h (by omega)
  rw [← hx,orderOf_units]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient x)

theorem skip (gn : Nat.gcd (n-1) n.totient ∣ (n-1)/q) (big : 1<n)
    (a : ZMod n) (top : a^(n-1)=1) : a^((n-1)/q)=1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((collapse big top).trans gn)

theorem missing (big : 1<n) (bad : ¬ n.Prime) :
    ∃ q ∈ (n-1).primeFactors, ∀ a : ZMod n, a^(n-1)=1 → a^((n-1)/q)=1 := by
  let g := Nat.gcd (n-1) n.totient
  have left : g ∣ n-1 := Nat.gcd_dvd_left _ _
  have right : g ∣ n.totient := Nat.gcd_dvd_right _ _
  have eq : g*((n-1)/g)=n-1 := Nat.mul_div_cancel' left
  have ne : (n-1)/g ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    have lt := Nat.totient_lt n big
    have le := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) right
    exact bad ((Nat.totient_eq_iff_prime (by omega)).mp (by omega))
  obtain ⟨q,h,d⟩ := Nat.exists_prime_and_dvd ne
  have dq := d.trans (Nat.div_dvd_of_dvd left)
  refine ⟨q,h.mem_primeFactors dq (by omega),skip ?_ big⟩
  have t := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd left) d
  rw [Nat.div_div_self left (by omega)] at t
  exact t

/-- Flexible row-wise choices, with neither a common base nor a product test. -/
theorem secure (big : 1<n) (rows : ∀ q ∈ (n-1).primeFactors,
    ∃ a : ZMod n, a^(n-1)=1 ∧ a^((n-1)/q) ≠ 1) : n.Prime := by
  by_contra bad
  obtain ⟨q,hq,fail⟩ := missing big bad
  obtain ⟨a,x,y⟩ := rows q hq
  exact y (fail a x)

theorem decideReady (big : 1<n) {v : ZMod n × ZMod n}
    (ok : Ready (n-1) (n-1) (fun x k => x^k=1) v) : n.Prime := by
  apply secure big
  intro q hq
  rcases ok.2.2 q hq with y | y
  · exact ⟨v.1,ok.1,y⟩
  exact ⟨v.2,ok.2.1,y⟩

def screen (n i : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n%2=1 ∧ (v.1^i=1 ∨ v.1^i= -1) ∧ (v.2^i=1 ∨ v.2^i= -1) ∧
    (v.1^i ≠ 1 ∨ v.2^i ≠ 1) ∧
    ((n-1).primeFactors.erase 2).filter (fun q => v.1^((n-1)/q) ≠ 1 ∨ v.2^((n-1)/q) ≠ 1) =
      (n-1).primeFactors.erase 2)

theorem same (n : ℕ) (v : ZMod n × ZMod n) :
    screen n ((n-1)/2) v = Relay.gate n ((n-1)/2) v := by
  rw [Bool.eq_iff_iff,screen,decide_eq_true_eq,filter_eq_self,Relay.exactGate]
  constructor
  · rintro ⟨big,h,sa,sb,s,t⟩
    have odd := Nat.odd_iff.mpr h
    have good : Ready (n-1) (n-1) (fun x k => x^k=1) v := by
      refine ⟨Relay.signs odd sa,Relay.signs odd sb,?_⟩
      intro q hq
      by_cases e : q=2
      · subst q
        exact s
      exact t q (mem_erase.mpr ⟨e,hq⟩)
    exact ⟨odd,decideReady big good,good⟩
  rintro ⟨odd,hp,a,b,t⟩
  let : Fact n.Prime := ⟨hp⟩
  exact ⟨hp.one_lt,Nat.odd_iff.mp odd,Relay.full odd a,Relay.full odd b,
    t 2 (Signed.both hp.one_lt odd).1,fun q hq => t q (mem_erase.mp hq).2⟩

def scan (n : ℕ) (z : Bits) :=
  if n<1296 then decide n.Prime else screen n ((n-1)/2) ((parts z).1,(parts z).2)

theorem sameWord (n : ℕ) (z : Bits) : scan n z = Relay.verdict n z := by
  rw [scan,same,Relay.verdict]

def fromRows (n : ℕ) (out : List Cell) :=
  screen n (digits Cell.ds out) (digits Cell.s out,digits Cell.u out)

theorem wired {z : Bits} {s : Debt} {r : Flow 0} {out : List Cell}
    (big : 1296 ≤ n) (g : Cut n z s r out) : fromRows n out = Relay.verdict n z := by
  have h := Relay.wired big g
  have l : (n-1)/2=digits Cell.ds out := g.small.1
  rw [fromRows,← l,same,l]
  exact h

/-- Omitting just the label 223 admits a composite beyond the finite wheel. -/
theorem control : ¬ Nat.Prime 1339 ∧ 1296 ≤ (1339 : ℕ) ∧ Nat.Coprime 1339 210 ∧
    1338=2*3*223 ∧ Nat.Prime 223 ∧
    (160 : ZMod 1339)^669= -1 ∧ (160 : ZMod 1339)^446 ≠ 1 ∧
    (∀ a : ZMod 1339, a^1338=1 → a^6=1) := by
  have cube : (160 : ZMod 1339)^3= -1 := by decide +kernel
  have six : (160 : ZMod 1339)^6=1 := by
    rw [show 6=3*2 by decide,pow_mul,cube]
    ring
  refine ⟨by decide +kernel,by decide,by decide,by decide,by decide +kernel,?_,?_,?_⟩
  · rw [show 669=6*111+3 by decide,pow_add,pow_mul,six,one_pow,one_mul,cube]
  · rw [show 446=6*74+2 by decide,pow_add,pow_mul,six,one_pow,one_mul]
    decide +kernel
  have tot : Nat.totient 1339=1224 := by
    rw [show 1339=13*103 by decide,Nat.totient_mul (by decide : Nat.Coprime 13 103),
      Nat.totient_prime (by decide : Nat.Prime 13),Nat.totient_prime (by decide : Nat.Prime 103)]
  exact skip (n := 1339) (q := 223) (by rw [tot]; decide) (by decide)

/-- A family of drop exponents implicitly encodes the labels it covers. -/
def key (N i : ℕ) := N / Nat.gcd N i

theorem extract (nz : N ≠ 0) (pr : q.Prime) (d : q ∣ N) (hit : N/q ∣ i)
    (live : ¬ N ∣ i) : key N i = q := by
  have gd := Nat.gcd_dvd_left N i
  have b := Nat.div_dvd_div_left gd (Nat.dvd_gcd (Nat.div_dvd_of_dvd d) hit)
  rw [Nat.div_div_self d nz] at b
  rcases (Nat.dvd_prime pr).mp b with h | h
  · have e := Nat.mul_div_cancel' gd
    rw [h,mul_one] at e
    have t := Nat.gcd_dvd_right N i
    rw [e] at t
    exact (live t).elim
  exact h

def keys (N : ℕ) (E : Finset ℕ) := E.image (key N)

def recover (N : ℕ) (E : Finset ℕ) :=
  (keys N E).filter (fun x => 1<x ∧ ∀ y ∈ keys N E, 1<y → y ∣ x → x=y)

/-- No primality oracle in recover: retain divisibility-minimal nontrivial keys. -/
theorem recovery (nz : N ≠ 0) {E : Finset ℕ}
    (cover : ∀ q ∈ N.primeFactors, ∃ i ∈ E, N/q ∣ i ∧ ¬ N ∣ i) :
    recover N E = N.primeFactors ∧ N.primeFactors.card ≤ E.card := by
  have sub : N.primeFactors ⊆ keys N E := by
    intro q h
    obtain ⟨i,hi,hit,live⟩ := cover q h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_image.mpr ⟨i,hi,extract nz pr d hit live⟩
  refine ⟨?_,(card_le_card sub).trans card_image_le⟩
  ext x
  constructor
  · intro h
    obtain ⟨m,big,lean⟩ := mem_filter.mp h
    obtain ⟨i,_,eq⟩ := mem_image.mp m
    have dx : x ∣ N := by
      rw [← eq]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N i)
    obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hq := pr.mem_primeFactors (d.trans dx) nz
    rw [lean q (sub hq) pr.one_lt d]
    exact hq
  intro h
  refine mem_filter.mpr ⟨sub h,(Nat.mem_primeFactors.mp h).1.one_lt,?_⟩
  intro y _ big dy
  exact ((Nat.dvd_prime (Nat.mem_primeFactors.mp h).1).mp dy |>.resolve_left (by omega)).symm

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Unified

import BitRace.Replay.StretchPairedDivide

/-!
A two-sided signed terminal, independent of how proposals are obtained.
Only the two half-exponents and odd drops are queried. A true full verifier
result itself forces primality; only then are field root alternatives used.
The converse uses integer parity and ring identities, even on composites.
The final service theorem reads the exponents and residues from the proved
division bank, not from an extra tape. No exponentiation clock is assumed.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Signed

open Finset Replay Producer Binary Coupled Intake Turn Bank Divide

variable {n : ℕ} {a t : ZMod n} {Q : Type}

def oddLabels (n : ℕ) :=
  ((n-1).primeFactors.erase 2).disjSum ((n+1).primeFactors.erase 2)

def product (a t : ZMod n) :=
  ∏ i ∈ oddLabels n, fastTag (n-1) (n+1) a t i

theorem both (big : 1 < n) (odd : Odd n) :
    2 ∈ (n-1).primeFactors ∧ 2 ∈ (n+1).primeFactors := by
  have := Nat.odd_iff.mp odd
  exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩⟩

theorem calls (big : 1 < n) (odd : Odd n) :
    2+(labels (n-1) (n+1)).card=2+(oddLabels n).card+2 := by
  obtain ⟨l,r⟩ := both big odd
  rw [labels,oddLabels,card_disjSum,card_disjSum]
  have := card_erase_add_one l
  have := card_erase_add_one r
  omega

theorem splitTags (big : 1 < n) (odd : Odd n) (a t : ZMod n) :
    (∏ i ∈ labels (n-1) (n+1), tag (n-1) (n+1) a t i) =
      ((a^((n-1)/2)-1)*(D t ((n+1)/2)-2))*product a t := by
  obtain ⟨l,r⟩ := both big odd
  rw [labels,product,oddLabels,tags,prod_disjSum,prod_disjSum,
    ← mul_prod_erase _ _ l,← mul_prod_erase _ _ r]
  simp only [tag]
  ring

theorem topPower (odd : Odd n) (a : ZMod n) :
    (a^((n-1)/2))^2=a^(n-1) := by
  have := Nat.odd_iff.mp odd
  rw [← pow_mul,Nat.div_mul_cancel (by omega : 2 ∣ n-1)]

theorem topTrace (odd : Odd n) (t : ZMod n) :
    (D t ((n+1)/2))^2-2=D t (n+1) := by
  have := Nat.odd_iff.mp odd
  rw [sq,← evenD,Nat.mul_div_cancel' (by omega : 2 ∣ n+1)]

theorem forced (c : Certificate n (n-1) (n+1) a t) :
    a^((n-1)/2)= -1 ∧ D t ((n+1)/2)= -2 := by
  have hp : n.Prime := (fullIff c.odd).mpr ⟨a,t,c⟩
  let : Fact n.Prime := ⟨hp⟩
  have mass := c.together
  rw [splitTags c.big c.odd] at mass
  have nonzero : ((a^((n-1)/2)-1)*(D t ((n+1)/2)-2))*product a t ≠ 0 := by
    intro e
    exact mass (by rw [e,zero_pow (Nat.two_pow_pos _).ne'])
  have lo : a^((n-1)/2) ≠ 1 := by
    intro e
    exact nonzero (by rw [e,sub_self,zero_mul,zero_mul])
  have hi : D t ((n+1)/2) ≠ 2 := by
    intro e
    exact nonzero (by rw [e,sub_self,mul_zero,zero_mul])
  have first : (a^((n-1)/2))^2=(1 : ZMod n)^2 := by rw [topPower c.odd,c.topA,one_pow]
  have second : (D t ((n+1)/2))^2=(2 : ZMod n)^2 := by
    have e := (topTrace c.odd t).trans c.topT
    linear_combination e
  exact ⟨(sq_eq_sq_iff_eq_or_eq_neg.mp first).resolve_left lo,
    (sq_eq_sq_iff_eq_or_eq_neg.mp second).resolve_left hi⟩

theorem unitEight (odd : Odd n) : IsUnit (8 : ZMod n) := by
  have h : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr odd.coprime_two_left
  rw [show (8 : ZMod n)=2^3 by ring]
  exact h.pow 3

theorem simplifyProduct (big : 1 < n) (odd : Odd n)
    (x : a^((n-1)/2)= -1) (y : D t ((n+1)/2)= -2) (e : ℕ) :
    (∏ i ∈ labels (n-1) (n+1), tag (n-1) (n+1) a t i)^e ≠ 0 ↔
      (product a t)^e ≠ 0 := by
  rw [splitTags big odd,x,y,show ((-1:ZMod n)-1)*(-2-2) = 8 by ring,mul_pow]
  constructor
  · exact fun h v => h (by rw [v,mul_zero])
  · intro h bad
    apply h
    exact ((unitEight odd).pow e).mul_left_cancel (bad.trans (mul_zero _).symm)

def half (n i j : ℕ) (v : ZMod n × ZMod n) := decide
  (1 < n ∧ n % 2=1 ∧ v.1^i= -1 ∧ fastD v.2 j= -2 ∧
    product v.1 v.2 ^ (2^Nat.clog 2 n.size) ≠ 0)

theorem equivalent (n : ℕ) (v : ZMod n × ZMod n) :
    half n ((n-1)/2) ((n+1)/2) v = fastVerify n v := by
  rw [Bool.eq_iff_iff,sameCheck,verifySpec,half,decide_eq_true_eq,fastDEq]
  constructor
  · rintro ⟨big,par,x,y,p⟩
    have odd := Nat.odd_iff.mpr par
    refine ⟨big,odd,dvd_rfl,dvd_rfl,?_,?_,(simplifyProduct big odd x y _).mpr p⟩
    · rw [← topPower odd,x]
      ring
    · rw [← topTrace odd,y]
      ring
  · intro c
    obtain ⟨x,y⟩ := forced c
    exact ⟨c.big,Nat.odd_iff.mp c.odd,x,y,(simplifyProduct c.big c.odd x y _).mp c.together⟩

def acceptHalf (n i j : ℕ) (v : ZMod n × ZMod n) :=
  unitGate v.1 v.2 && half n i j (fastProduce (n-1) (n+1) (dual v))

theorem sameAccept (n : ℕ) (v : ZMod n × ZMod n) :
    acceptHalf n ((n-1)/2) ((n+1)/2) v = check n v := by
  rw [acceptHalf,equivalent]
  rfl

def fromRows (n : ℕ) (out : List Cell) :=
  acceptHalf n (digits Cell.ds out) (digits Cell.du out)
    (digits Cell.s out,digits Cell.u out)

theorem wired {z : Bits} {s : Debt} {r : Flow 0} {out : List Cell}
    (big : 1296 ≤ n) (g : Cut n z s r out) :
    fromRows n out = test n z := by
  have l : (n-1)/2=digits Cell.ds out := g.small.1
  have h : (n+1)/2=digits Cell.du out := g.large.1
  have u : digits Cell.s out=(parts z).1 % n := congrArg Prod.fst g.coords
  have v : digits Cell.u out=(parts z).2 % n := congrArg Prod.snd g.coords
  rw [fromRows,← l,← h,sameAccept,u,v,ZMod.natCast_mod,ZMod.natCast_mod,
    test,ite_eq_right (not_lt.mpr big)]

theorem install (q : Q) (K : Later 0 Q) (ok : Eligible n) (work : Bits → ℕ)
    (service : ∀ (z : Bits) (s : Debt) (r : Flow 0) (out : List Cell), z.length=2*n.size →
      Cut n z s r out → Runs (Divide.linked q K) (leave s r q)
        [] [] (mount out) (wait (work z) (fromRows n out))) :
    Runs (Divide.linked q K) (rd none) n.bits [] [] (Intake.trace n (Divide.load n work)) := by
  apply Divide.connect q K ok work
  intro z s r out h a
  rw [← wired ok.1 a]
  exact service z s r out h a

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Signed

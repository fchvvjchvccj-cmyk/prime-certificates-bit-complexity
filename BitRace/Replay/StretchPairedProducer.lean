import BitRace.Replay.StretchPairedChart

/-!
Deterministic arithmetic proposal and recheck. No factor is supplied by an
oracle here: the definitions explicitly use primeFactors and factorization.
Their cost, and that of all long powers, is NOT the frozen machine clock.
The real input coverage is on four fixed-width ordinary words. Acceptance
on arbitrary n still requires the original single-trace certificate.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Producer

open Finset Chart

variable {n p F H R q : ℕ}

def block (R : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  ∏ q ∈ R.primeFactors with P q, q ^ R.factorization q

theorem blockLabel {P : ℕ → Prop} [DecidablePred P] (pr : q.Prime)
    (d : q ∣ block R P) : q ∈ R.primeFactors ∧ P q := by
  unfold block at d
  obtain ⟨k,hk,e⟩ := (pr.prime.dvd_finsetProd_iff _).mp d
  obtain ⟨mem,yes⟩ := mem_filter.mp hk
  have h := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors mem)).mp
    (pr.dvd_of_dvd_pow e)
  rw [h]
  exact ⟨mem,yes⟩

structure Split (R A B : ℕ) (P Q : ℕ → Prop) : Prop where
  product : A*B=R
  coprime : A.Coprime B
  left : ∀ q ∈ A.primeFactors, P q
  right : ∀ q ∈ B.primeFactors, Q q

theorem assign {P Q : ℕ → Prop} [DecidablePred P] (nz : R ≠ 0)
    (all : ∀ q ∈ R.primeFactors, P q ∨ Q q) :
    Split R (block R P) (R / block R P) P Q := by
  let A := block R P
  let B := block R (fun q => ¬P q)
  have e : A*B=R := by
    unfold A B block
    rw [prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization nz).symm
  have pos : 0 < A := Nat.pos_of_dvd_of_pos ⟨B,e.symm⟩ (Nat.pos_of_ne_zero nz)
  have b : R/A=B := by
    calc
      R/A = A*B/A := congrArg (fun k => k/A) e.symm
      _ = B := Nat.mul_div_cancel_left _ pos
  change Split R A (R/A) P Q
  rw [b]
  refine ⟨e,?_,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro q pr d t
    exact (blockLabel pr t).2 (blockLabel pr d).2
  · intro q h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact (blockLabel pr d).2
  · intro q h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨mem,no⟩ := blockLabel pr d
    exact (all q mem).resolve_left no

def powerValue (F : ℕ) (a b : ZMod n) :=
  let A := block F (fun q => a^((n-1)/q) ≠ 1)
  let B := F/A
  a^((n-1)/A) * b^((n-1)/B)

def traceValue (H : ℕ) (s u : ZMod n) :=
  let A := block H (fun q => D s ((n+1)/q) ≠ 2)
  let B := H/A
  joined s u ((n+1)/A) ((n+1)/B)

theorem powerOrder {a b : ZMod n} (big : 1 < n) (d : F ∣ n-1)
    (ok : Ready (n-1) F (fun t i => t^i = 1) (a,b)) :
    orderOf (powerValue F a b)=F := by
  have pos : 0 < n-1 := by omega
  have sp := assign (P := fun q => a^((n-1)/q) ≠ 1) (Q := fun q => b^((n-1)/q) ≠ 1)
    (Nat.pos_of_dvd_of_pos d pos).ne' ok.2.2
  exact (jointOrder (x := a) (y := b) pos ((dvd_of_eq sp.product).trans d)
    sp.coprime ok.1 ok.2.1 sp.left sp.right).trans sp.product

theorem traceOrder {s u : ZMod p} (hp : p.Prime) (odd : Odd p) (d : H ∣ p+1)
    (ok : Pass p H s u) (k : ℕ) : D (traceValue H s u) k=2 ↔ H ∣ k := by
  have sp := assign (P := fun q => D s ((p+1)/q) ≠ 2)
    (Q := fun q => D (decode s u) ((p+1)/q) ≠ 2)
    (Nat.pos_of_dvd_of_pos d (by omega)).ne' ok.tests.2.2
  exact exactJoin hp odd ok d sp.product sp.coprime sp.left sp.right k

abbrev Quad (T : Type) := (T × T) × (T × T)
abbrev Seeds (n : ℕ) := Quad (ZMod n)
abbrev Words (n : ℕ) := Quad (Fin (2^n.size))

def produce (F H : ℕ) (z : Seeds n) : ZMod n × ZMod n :=
  (powerValue F z.1.1 z.1.2,traceValue H z.2.1 z.2.2)

theorem mint {z : Seeds p} (hp : p.Prime) (odd : Odd p) (l : F ∣ p-1) (r : H ∣ p+1)
    (ordinary : Ready (p-1) F (fun t i => t^i = 1) z.1) (chart : Pass p H z.2.1 z.2.2) :
    Certificate p F H (produce F H z).1 (produce F H z).2 := by
  let : Fact p.Prime := ⟨hp⟩
  have o : orderOf (produce F H z).1 = F := powerOrder hp.one_lt l ordinary
  have ha (i : ℕ) : (produce F H z).1^i=1 ↔ F ∣ i := by
    rw [← orderOf_dvd_iff_pow_eq_one,o]
  have ht (i : ℕ) : D (produce F H z).2 i=2 ↔ H ∣ i := traceOrder hp odd r chart i
  refine ⟨hp.one_lt,odd,l,r,(ha F).mpr dvd_rfl,(ht H).mpr dvd_rfl,
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ?_)⟩
  intro i hi
  rcases i with q|q
  · have mem : q ∈ F.primeFactors := Finset.inl_mem_disjSum.mp hi
    change (produce F H z).1^(F/q)-1 ≠ 0
    exact sub_ne_zero.mpr fun e => properDrop mem ((ha _).mp e)
  · have mem : q ∈ H.primeFactors := Finset.inr_mem_disjSum.mp hi
    change D (produce F H z).2 (H/q)-2 ≠ 0
    exact sub_ne_zero.mpr fun e => properDrop mem ((ht _).mp e)

/-- The verifier receives just two residues. This definition covers the full
orders, so it must pay for both prime supports at verification time. -/
def verify (n : ℕ) (v : ZMod n × ZMod n) : Bool :=
  decide (1 < n ∧ n%2 = 1 ∧ v.1^(n-1) = 1 ∧ D v.2 (n+1) = 2 ∧
    (∏ i ∈ labels (n-1) (n+1), tag (n-1) (n+1) v.1 v.2 i) ^ (2 ^ Nat.clog 2 n.size) ≠ 0)

theorem verifySpec (v : ZMod n × ZMod n) :
    verify n v = true ↔ Certificate n (n-1) (n+1) v.1 v.2 := by
  rw [verify,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,Nat.odd_iff.mpr b,dvd_rfl,dvd_rfl,c,d,e⟩
  · intro c
    exact ⟨c.big,Nat.odd_iff.mp c.odd,c.topA,c.topT,c.together⟩

theorem verifySound {v : ZMod n × ZMod n} (h : verify n v = true) : n.Prime := by
  have c := (verifySpec v).mp h
  exact (fullIff c.odd).mpr ⟨v.1,v.2,c⟩

def unitGate (s u : ZMod n) := decide (s^2 ≠ 4 ∧ den s u * (den s u)⁻¹ = 1)

def accept (n : ℕ) (z : Seeds n) : Bool :=
  unitGate z.2.1 z.2.2 && verify n (produce (n-1) (n+1) z)

theorem acceptSound {z : Seeds n} (ok : accept n z = true) : n.Prime := by
  rw [accept,Bool.and_eq_true_iff] at ok
  exact verifySound ok.2

theorem active (hp : p.Prime) (odd : Odd p) (big : 216 ≤ p) :
    ∃ S : Finset (Seeds p), p^4 < 21*S.card ∧ ∀ z ∈ S, accept p z = true := by
  obtain ⟨S,h,all⟩ := rawMass hp odd big dvd_rfl dvd_rfl
  refine ⟨S,h,fun z hz => ?_⟩
  obtain ⟨l,r⟩ := all z hz
  rw [accept,Bool.and_eq_true_iff,unitGate,decide_eq_true_eq,verifySpec]
  exact ⟨⟨r.regular,r.guard⟩,mint (z := z) hp odd dvd_rfl dvd_rfl l r⟩

def unpack (n : ℕ) (w : Words n) : Seeds n :=
  (((w.1.1.val : ZMod n),(w.1.2.val : ZMod n)),((w.2.1.val : ZMod n),(w.2.2.val : ZMod n)))

def packed [NeZero n] (z : ZMod n) : Fin (2^n.size) :=
  ⟨z.val,(ZMod.val_lt z).trans (Nat.lt_size_self _)⟩

def encode [NeZero n] (z : Seeds n) : Words n :=
  ((packed z.1.1,packed z.1.2),(packed z.2.1,packed z.2.2))

theorem decodeWords [NeZero n] (z : Seeds n) : unpack n (encode z) = z := by
  rcases z with ⟨⟨a,b⟩,s,u⟩
  simp only [unpack,encode,packed,ZMod.natCast_zmod_val]

theorem space (n : ℕ) : Fintype.card (Words n) = (2^n.size)^4 := by
  simp only [Words,Quad,Fintype.card_prod,Fintype.card_fin]
  ring

theorem wordMass (hp : p.Prime) (odd : Odd p) (big : 216 ≤ p) :
    ∃ W : Finset (Words p), Fintype.card (Words p) < 336*W.card ∧
      ∀ w ∈ W, accept p (unpack p w) = true := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S,h,all⟩ := active hp odd big
  have inj : Function.Injective (encode (n := p)) :=
    Function.LeftInverse.injective (decodeWords (n := p))
  refine ⟨S.image encode,?_,?_⟩
  · rw [card_image_of_injective _ inj,space]
    exact wordEnvelope hp.pos h
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  rw [decodeWords]
  exact all z hz

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Producer

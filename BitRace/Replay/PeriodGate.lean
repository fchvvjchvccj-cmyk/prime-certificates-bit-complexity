import BitRace.Replay.PeriodLink

/-! Merge certificates using only the period overlap. Every extra
test has its own explicitly named pair of small divisors. -/
namespace BitRace.PowerClass
open Polynomial Finset
variable {n h k p : ℕ}

def Local (n h : ℕ) : Option (ZMod n)[X] → Prop
  | none => 1 < h ∧ n.Coprime h ∧ period n h = h.totient
  | some P => Pass n h P

def Restricts (n h : ℕ) :=
  1 < h ∧ n.Coprime h ∧ ∀ p : ℕ, p.Prime → p ∣ n → Orbit n h p

theorem Local.sound {u : Option (ZMod n)[X]} (ok : Local n h u) : Restricts n h := by
  cases u with
  | none => exact ⟨ok.1,ok.2.1,fun _ _ dv => universal ok.1 ok.2.1 ok.2.2 dv⟩
  | some P => exact ⟨ok.1,ok.2.1,fun _ hp dv => Pass.constrain ok hp dv⟩

structure TestPair (n : ℕ) where
  u : ℕ
  v : ℕ
  proof : Option (ZMod n)[X]

variable {m : ℕ}

noncomputable def part (e : TestPair n) := Nat.gcd (period n e.u) (period n e.v)

noncomputable def shared (h k : ℕ) (L : Fin m → TestPair n) :=
  Nat.lcm (period n (Nat.gcd h k)) (univ.lcm (fun i => part (L i)))

def Fits (h k : ℕ) (L : Fin m → TestPair n) :=
  Nat.gcd (period n h) (period n k) ∣ shared h k L ∧
  ∀ i, let e := L i
       0 < e.u ∧ e.u ∣ h ∧ 0 < e.v ∧ e.v ∣ k ∧ Local n (Nat.lcm e.u e.v) e.proof

theorem align {x y : ℕ} {L : Fin m → TestPair n} (ph : 0 < h)
    (a : n.Coprime h) (b : n.Coprime k) (hx : p ≡ n^x [MOD h]) (hy : p ≡ n^y [MOD k])
    (hp : p.Prime) (dv : p ∣ n) (fit : Fits h k L) :
    x ≡ y [MOD Nat.gcd (period n h) (period n k)] := by
  apply Nat.ModEq.of_dvd fit.1
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have c := a.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k ph) c).mp
      ((hx.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hy.of_dvd (Nat.gcd_dvd_right _ _)))
  · rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨u,uh,v,vk,ok⟩ := fit.2 i
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp
      (link u v uh vk a b hx hy (ok.sound.2.2 p hp dv)))

theorem combine {L : Fin m → TestPair n} (left : Restricts n h)
    (right : Restricts n k) (fit : Fits h k L) : Restricts n (Nat.lcm h k) := by
  have ph := left.1
  have pk := right.1
  have positive := Nat.lcm_pos (by omega : 0 < h) (by omega : 0 < k)
  have large := Nat.le_of_dvd positive (Nat.dvd_lcm_left h k)
  have a := left.2.1
  have b := right.2.1
  refine ⟨by omega,(a.mul_right b).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
  intro p hp dv
  obtain ⟨x,_,hx⟩ := left.2.2 p hp dv
  obtain ⟨y,_,hy⟩ := right.2.2 p hp dv
  exact assemble (by omega) (by omega) a b hx hy (align (by omega) a b hx hy hp dv fit)

inductive Plan (n : ℕ) where
  | leaf (h : ℕ) (w : Option (ZMod n)[X])
  | join (l r : Plan n) (m : ℕ) (L : Fin m → TestPair n)

namespace Plan

def base : Plan n → ℕ
  | leaf h _ => h
  | join l r _ _ => Nat.lcm l.base r.base

def Valid : Plan n → Prop
  | leaf h w => Local n h w
  | join l r _ L => l.Valid ∧ r.Valid ∧ Fits l.base r.base L

theorem sound {T : Plan n} (h : T.Valid) : Restricts n T.base := by
  induction T with
  | leaf _ _ => exact Local.sound h
  | join _ _ _ _ ih jh => exact combine (ih h.1) (jh h.2.1) h.2.2

end Plan
end BitRace.PowerClass


/-! A finite set of possible residues for every small prime
divisor. The largest modulus need not divide n-1. -/
namespace BitRace.PowerClass
open Finset Polynomial
variable {n m i x : ℕ}

def Clean (n m : ℕ) :=
  ∀ i < period n m, let y := n^i % m
                    1 < y → y^2 ≤ n → ¬ y ∣ n

theorem exclude (two : 2 ≤ n) (wide : n < m^2) (all : Restricts n m)
    (clean : Clean n m) : n.Prime := by
  by_contra bad
  have pr := Nat.minFac_prime (show n ≠ 1 by omega)
  have dv := Nat.minFac_dvd n
  have sq := Nat.minFac_sq_le_self (by omega) bad
  have lt : n.minFac < m := by
    by_contra! ge
    exact wide.not_ge ((Nat.pow_le_pow_left ge 2).trans sq)
  obtain ⟨j,hj,e⟩ := all.2.2 _ pr dv
  change n.minFac % m = n^j % m at e
  rw [Nat.mod_eq_of_lt lt] at e
  have test := clean j hj
  dsimp only at test
  rw [← e] at test
  exact test pr.one_lt sq dv

theorem clear (hp : n.Prime) (m : ℕ) : Clean n m := by
  intro i _
  dsimp only
  intro hy sq dv
  have eq := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
  rw [eq] at sq
  have := hp.one_lt
  nlinarith

def Checked (n : ℕ) (T : Plan n) :=
  2 ≤ n ∧ T.Valid ∧ n < T.base^2 ∧ Clean n T.base

theorem exact_plan {T : Plan n} (h : Checked n T) : n.Prime :=
  exclude h.1 h.2.2.1 (Plan.sound h.2.1) h.2.2.2

theorem direct (hp : n.Prime) (cop : n.Coprime m) (wide : n < m^2) :
    ∃ P : (ZMod n)[X], Checked n (.leaf m (some P)) := by
  have pos : 1 < m := by
    by_contra! le
    have := Nat.pow_le_pow_left le 2
    have := hp.one_lt
    nlinarith
  obtain ⟨P,ok⟩ := available hp pos cop
  exact ⟨P,hp.two_le,ok,wide,clear hp m⟩

theorem plus (hp : n.Prime) :
    ∃ P : (ZMod n)[X], Checked n (.leaf (n+1) (some P)) ∧ P.natDegree = 2 := by
  have cop : n.Coprime (n+1) := by simp
  have hi := hp.one_lt
  obtain ⟨P,ok⟩ := available hp (by omega : 1 < n+1) cop
  have low : n < (n+1)^2 := by nlinarith
  refine ⟨P,⟨hp.two_le,ok,low,clear hp _⟩,?_⟩
  rw [ok.2.2.2.1]
  have dv : period n (n+1) ∣ 2 := by
    apply (returns (by omega) cop).mpr
    have m := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (n+1))).mul_right (n-1)
    have square : (n+1)*(n-1)=n^2-1 := by
      apply Nat.eq_sub_of_add_eq
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [ht,Nat.succ_sub_one,Nat.succ_eq_add_one];ring
    rw [square,zero_mul] at m
    simpa only [Nat.sub_add_cancel (by nlinarith : 1 ≤ n^2),zero_add] using m.add_right 1
  rcases (Nat.dvd_prime Nat.prime_two).mp dv with one|two
  · have power := (returns (by omega) cop).mp (show period n (n+1) ∣ 1 by rw [one])
    rw [pow_one] at power
    have := power.eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact two

end BitRace.PowerClass

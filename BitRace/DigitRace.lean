import BitRace.Replay.DigitEuclid
import BitRace.Replay.DigitCheck

/-! A uniform sufficient local size. If a is the bit length divided
by ten, rounded up, F at least 2 * (2^a)^3 suffices. -/
namespace BitRace.DigitClass
open ShortSeeds.Fourth
variable {n F D E B : ℕ}

def rank (n : ℕ) := (n.size+9)/10
def sizeGate (n : ℕ) := 2*(2^rank n)^3

theorem ceiling (n : ℕ) : n < ((2:ℕ)^rank n)^10 := by
  rw [← pow_mul]
  exact Nat.size_le.mp (by unfold rank;omega)

theorem room_of_gate (fm : Form n F D E) (big : sizeGate n ≤ F) (two : 2 ≤ n) :
    ∃ B, Room F E B := by
  have lo : 0 < rank n := by
    have h := Nat.lt_size.mpr (show 2^1 ≤ n from two)
    unfold rank
    omega
  let u := 2^(rank n - 1)
  have up : 0 < u := by unfold u;positivity
  have e : 2^rank n = u*2 := by
    unfold u
    rw [← pow_succ,Nat.sub_add_cancel lo]
  have f : 16*u^3 ≤ F := by
    unfold sizeGate at big
    rw [e] at big
    convert big using 1
    ring
  have bound : F^2*E < n := by
    obtain ⟨eq,_⟩ := fm
    nlinarith [Nat.zero_le (F*D)]
  have hi := ceiling n
  rw [e] at hi
  have fit : E < 4*u^4 := by
    by_contra! no
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left f 2) no
    have same : (16*u^3)^2*(4*u^4) = (u*2)^10 := by ring
    rw [same] at h
    exact hi.not_ge (h.trans bound.le)
  refine ⟨u,up,?_,by omega⟩
  have cut := Nat.mul_le_mul_right u f
  nlinarith

theorem layout (two : 2 ≤ n) (div : F ∣ n-1) (big : sizeGate n ≤ F) :
    ∃ D E B, Form n F D E ∧ Room F E B := by
  obtain ⟨r,eq⟩ := div
  have fp : 0 < F := lt_of_lt_of_le (by unfold sizeGate;positivity) big
  have fm : Form n F (r%F) (r/F) := by
    exact ⟨by rw [Nat.mod_add_div,← eq];omega,Nat.mod_lt _ fp⟩
  obtain ⟨B,room⟩ := room_of_gate fm big two
  exact ⟨_,_,B,fm,room⟩

theorem strong (big : sizeGate n ≤ F) : n ≤ F^4 := by
  have h : (2^rank n)^3 ≤ F := by unfold sizeGate at big;omega
  refine (ceiling n).le.trans (le_trans ?_ (Nat.pow_le_pow_left h _))
  rw [← pow_mul (2^rank n) 3 4]
  exact Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^rank n) (by decide : 10 ≤ 3*4)

theorem eligible (hb : 65 ≤ n.size) :
    3 ≤ sizeGate n ∧ sizeGate n ≤ n-1 := by
  have e : sizeGate n = 2^(rank n*3+1) := by
    unfold sizeGate
    rw [← pow_mul,pow_succ']
  have le := Nat.lt_size.mp (show rank n*3+1+1 < n.size by unfold rank;omega)
  rw [pow_succ] at le
  have up : 2^2 ≤ 2^(rank n*3+1) := Nat.pow_le_pow_right (by decide) (by unfold rank;omega)
  rw [e]
  omega

end BitRace.DigitClass


/-! The common-factor certificate with a linear congruence,
one quadratic and two cubic polynomials. -/
namespace BitRace.DigitClass
open Relations ShortSeeds.Fourth
variable {n F : ℕ}

def Passed (n F : ℕ) (v : Diagram F) (W : ListData) :=
  localTest n F v = true ∧ Check n F W

def Found (n : ℕ) := ∃ (F : ℕ) (v : Diagram F) (W : ListData), Passed n F v W

theorem complete (hp : n.Prime) (hb : 65 ≤ n.size)
    (big : sizeGate n ≤ F) (div : F ∣ n-1) :
    ∃ (v : Diagram F) (W : ListData), Passed n F v W := by
  obtain ⟨v,hv⟩ := local_witness hp ((eligible hb).1.trans big) (strong big) div
  obtain ⟨D,E,B,fm,r⟩ := layout hp.two_le div big
  obtain ⟨W,hw⟩ := exists_check hp fm r
  exact ⟨v,W,hv,hw⟩

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨F,v,W,ok,checked⟩ := h
  exact checked.prime (of_decide_eq_true ok).1 (common ok)

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  exact ⟨n-1,complete hp hb (eligible hb).2 (dvd_refl _)⟩

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.DigitClass

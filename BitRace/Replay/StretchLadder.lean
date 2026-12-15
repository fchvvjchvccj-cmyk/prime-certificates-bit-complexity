import BitRace.Replay.StretchTap

/-! A quotient-free test for a prime cyclotomic cut. Only the sparse
monic divisor is supplied. The other factor and all h coefficients of
the cyclotomic are implicit. Each incoming binary digit of h needs
one polynomial square, shifts, additions and one monic reduction. -/
namespace BitRace.PowerClass.Stretch.Sparse
open Polynomial Finset
variable {R : Type} [CommRing R]

noncomputable def geom (R : Type) [CommRing R] (m : ℕ) : R[X] :=
  ∑ i ∈ range m, (X:R[X])^i

noncomputable def twice (v : R[X]) : R[X] := (X-1)*v^2 + v + v

noncomputable def appendBit (b : Bool) (v : R[X]) : R[X] :=
  if b then X*twice v+1 else twice v

noncomputable def ladder (P : R[X]) : Bits → R[X]
  | [] => 1 %ₘ P
  | b::bs => appendBit b (ladder P bs) %ₘ P

theorem doubled (R : Type) [CommRing R] (m : ℕ) :
    geom R (2*m) = twice (geom R m) := by
  have eq : (X:R[X])^m = (geom R m)*(X-1)+1 := by
    rw [geom,geom_sum_mul,sub_add_cancel]
  have split : geom R (2*m) = geom R m + X^m*geom R m := by
    rw [two_mul,geom,sum_range_add,geom,mul_sum]
    simp only [pow_add]
  rw [split,eq,twice]
  ring

theorem digit (R : Type) [CommRing R] (b : Bool) (bs : Bits) :
    geom R (nat (b::bs)) = appendBit b (geom R (nat bs)) := by
  cases b with
  | false => exact doubled R (nat bs)
  | true =>
    change geom R (2*nat bs+1) = X*twice (geom R (nat bs))+1
    rw [← doubled,geom,geom,geom_sum_succ]

theorem step_div {P v w : R[X]} (b : Bool) (fit : P ∣ v-w) :
    P ∣ appendBit b v - appendBit b w := by
  have fact : P ∣ twice v - twice w := by
    rw [show twice v - twice w = (v-w)*((X-1)*(v+w)+2) by unfold twice;ring]
    exact dvd_mul_of_dvd_left fit _
  cases b with
  | false => exact fact
  | true =>
    change P ∣ (X*twice v+1) - (X*twice w+1)
    rw [add_sub_add_right_eq_sub,← mul_sub]
    exact dvd_mul_of_dvd_right fact _

theorem ladder_eq {P : R[X]} (m : P.Monic) (bs : Bits) :
    ladder P bs = geom R (nat bs) %ₘ P := by
  induction bs with
  | nil => rw [ladder,nat,geom,geom_sum_one]
  | cons b bs ih =>
    rw [ladder,ih,digit]
    exact modByMonic_eq_of_dvd_sub m (step_div b (dvd_modByMonic_sub _ _))

theorem test {P : R[X]} (m : P.Monic) (bs : Bits) [Fact (nat bs).Prime] :
    ladder P bs = 0 ↔ P ∣ cyclotomic (nat bs) R := by
  rw [ladder_eq m,modByMonic_eq_zero_iff_dvd m,geom,cyclotomic_prime]

theorem bound [Nontrivial R] {P : R[X]} (m : P.Monic) (bs : Bits) :
    (ladder P bs).degree < P.degree := by
  rw [ladder_eq m]
  exact degree_modByMonic_lt _ m

variable {n : ℕ}

theorem certificate [Nontrivial (ZMod n)] (p : Tape) (h : Bits) [Fact (nat h).Prime] :
    ladder (read n p) h = 0 ↔ ∃ Q : (ZMod n)[X], Q.Monic ∧
      read n p * Q = cyclotomic (nat h) (ZMod n) := by
  have mp := (monic (n:=n) p).1
  rw [test mp]
  constructor
  · rintro ⟨Q,e⟩
    refine ⟨Q,Monic.of_mul_monic_left mp ?_,e.symm⟩
    rw [← e]
    exact cyclotomic.monic _ _
  · rintro ⟨Q,_,e⟩
    exact ⟨Q,e.symm⟩

end BitRace.PowerClass.Stretch.Sparse

namespace BitRace.PowerClass.Stretch.Sparse
open Replay
variable {S : Type}

/-- The address space is fixed before the input or degree is seen. -/
theorem finite [Fintype S] : Nonempty (Fintype (Exchange.Positions Parser 0 1 S)) :=
  ⟨inferInstance⟩

theorem reject_now {L : S → Cmd S} {bits w : Bits} (yes no : S)
    (stops : L no = .halt false) (malformed : ¬ ∃ p, bits=packet p) :
    Runs (Exchange.table echo (fun q => if q=.ok then yes else no) L)
      (.inl (.next .row)) w bits [] (timed (4*bits.length+2) (.halt false)) :=
  reject yes no malformed (.halt stops)

theorem check_cost {n d : ℕ} {p : Tape} (ok : Clean n p) (fit : width p < 2^d) :
    4*(packet p).length+2 ≤ 8*(d+n.size)*slots p+2 := by
  rw [packet_size]
  have bound := Nat.mul_le_mul_left 4 (economy p ok fit)
  rw [← mul_assoc,← mul_assoc] at bound
  exact Nat.add_le_add_right bound _

end BitRace.PowerClass.Stretch.Sparse

namespace BitRace.PowerClass.Stretch.Sparse
open Polynomial

theorem max_slots (p : Tape) : slots p ≤ width p := by
  induction p with
  | top g => exact nat_pos g
  | more g v r ih =>
    rw [slots,width]
    have := nat_pos g
    omega

theorem fit_cut {n : ℕ} [NeZero n] [Nontrivial (ZMod n)] (key : Bits)
    [prime : Fact (nat key).Prime] {P : (ZMod n)[X]} (m : P.Monic)
    (d : P ∣ cyclotomic (nat key) (ZMod n)) :
    ∃ p, read n p=P ∧ Clean n p ∧ slots p=count P ∧ width p=P.natDegree+1 ∧
      ladder (read n p) key = 0 ∧
        4*(packet p).length+2 ≤ 8*((nat key).size+n.size)*count P+2 := by
  obtain ⟨p,e,small,clean⟩ := encode P m
  have size := (monic (n:=n) p).2
  rw [e] at size
  have low := m.natDegree_le_of_dvd (cyclotomic_ne_zero _ _) d
  rw [natDegree_cyclotomic] at low
  have room : width p ≤ nat key := by
    have := Nat.totient_lt (nat key) prime.out.one_lt
    omega
  refine ⟨p,e,clean,small,size.symm,?_,?_⟩
  · rw [e]
    exact (test m key).mpr d
  · rw [← small]
    exact check_cost clean (room.trans_lt (Nat.lt_size_self _))

end BitRace.PowerClass.Stretch.Sparse

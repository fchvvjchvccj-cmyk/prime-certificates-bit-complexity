import BitRace.Replay.StretchGear

/-! Scalar specialization. The only scaled multiplication here is
a*b*mu, where the radix rho has inverse mu. Inputs and outputs stay
in the same scaling throughout, including the two ladder registers. -/
namespace BitRace.PowerClass.Stretch.Sparse.Mont
open Polynomial Finset
variable {R : Type} [CommRing R] {ρ μ : R}

def times (μ x y : R) := x*y*μ

def advance (μ a : R) (s : R × R) (b : Bool) : R × R :=
  let power := times μ s.1 s.1
  let total := times μ s.1 s.2+s.2
  if b then (times μ power a,total+power) else (power,total)

def pair (ρ a : R) (m : ℕ) : R × R := (ρ*a^m,ρ*∑ i ∈ range m, a^i)

theorem times_eq (inv : ρ*μ=1) (x y : R) :
    times μ (ρ*x) (ρ*y)=ρ*(x*y) := by
  rw [times,show ρ*x*(ρ*y)*μ=ρ*(x*y)*(ρ*μ) by ring,inv,mul_one]

theorem transition (inv : ρ*μ=1) (a : R) (m : ℕ) (b : Bool) :
    advance μ (ρ*a) (pair ρ a m) b = pair ρ a (2*m + if b then 1 else 0) := by
  have even : (∑ i ∈ range (2*m), a^i) =
      a^m*(∑ i ∈ range m, a^i)+(∑ i ∈ range m, a^i) := by
    rw [two_mul,sum_range_add,mul_sum,add_comm]
    simp only [pow_add]
  have pw : a^(2*m)=a^m*a^m := by rw [two_mul,pow_add]
  cases b with
  | false =>
    change (times μ (ρ*a^m) (ρ*a^m),times μ (ρ*a^m) (ρ*∑ i ∈ range m, a^i)+
      ρ*∑ i ∈ range m, a^i) = pair ρ a (2*m)
    rw [pair,even,pw,times_eq inv,times_eq inv,mul_add]
  | true =>
    change (times μ (times μ (ρ*a^m) (ρ*a^m)) (ρ*a),
      times μ (ρ*a^m) (ρ*∑ i ∈ range m, a^i)+ρ*(∑ i ∈ range m, a^i)+
      times μ (ρ*a^m) (ρ*a^m)) = pair ρ a (2*m+1)
    rw [pair,pow_succ,sum_range_succ,even,pw,times_eq inv,times_eq inv,times_eq inv,
      mul_add,mul_add]

theorem walk (inv : ρ*μ=1) (a : R) (key : Bits) :
    key.reverse.foldl (advance μ (ρ*a)) (ρ*a,ρ) = pair ρ a (nat key) := by
  induction key with
  | nil => simp [nat,pair]
  | cons x xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,transition inv,nat]

theorem scalar_test (inv : ρ*μ=1) (a : R) (key : Bits) [Fact (nat key).Prime] :
    (key.reverse.foldl (advance μ (ρ*a)) (ρ*a,ρ)).2 = 0 ↔
      ladder (X-C a) key = 0 := by
  rw [walk inv,test (monic_X_sub_C a),dvd_iff_isRoot,IsRoot.def,cyclotomic_prime]
  simp only [pair,eval_finsetSum,eval_pow,eval_X]
  constructor
  · intro zero
    have h := congrArg (fun q : R => q*μ) zero
    change ρ*(∑ i ∈ range (nat key),a^i)*μ=0*μ at h
    rw [mul_right_comm,inv,one_mul,zero_mul] at h
    exact h
  · intro zero
    rw [zero,mul_zero]

end BitRace.PowerClass.Stretch.Sparse.Mont

/-! Conditional allowance for a physical scalar callback. No inference
that the callback exists, or that an arbitrary word fits, is used. -/
namespace BitRace.PowerClass.Stretch.Sparse.Mont
open Replay Drive

def cycle (K J : ℕ) := (20*K+8)*J+4
def brick (K J : ℕ) := (3*J+19)*cycle K J

/-- Allow J+4 full transfers per scaled product, two per addition and
three for the remaining work. This is a sufficient local contract. -/
theorem per_digit (K J : ℕ) :
    3*((J+4)*cycle K J) + 2*(2*cycle K J) + 3*cycle K J = brick K J := by
  unfold brick
  ring

theorem eight {K : ℕ} (pos : 0<K) (J : ℕ) :
    8*(brick K J+6)+3 ≤ nineteen K J := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [nineteen_eq,brick,cycle,Nat.succ_eq_add_one]
  have bound := Nat.le_add_right (8*((3*J+19)*((20*(k+1)+8)*J+4)+6)+3)
    ((448*k+610)*J^2+(122*k+28)*J+(2108*k+2281))
  exact bound.trans_eq (by ring)

theorem indexed {K J m : ℕ} (pos : 0<K) (words : 0<m)
    (xs : Bits) (short : xs.length ≤ 8*m) :
    xs.length*(brick K J+6)+3 ≤ m*nineteen K J := by
  have lim := Nat.mul_le_mul_left m (eight pos J)
  rw [mul_add,mul_left_comm m 8,← mul_assoc,mul_comm 8 m] at lim
  have len := Nat.mul_le_mul_right (brick K J+6) short
  rw [mul_comm 8 m] at len
  omega

variable {R : Type} {K J : ℕ}
    {act : R × R → Bool → R × R} {cost : R × R → Bool → ℕ}

theorem fees (limit : ∀ v b, cost v b ≤ brick K J) (xs : Bits) (v : R × R) :
    spent act cost xs v ≤ xs.length*brick K J := by
  induction xs generalizing v with
  | nil => simp [spent]
  | cons b bs ih =>
    rw [spent,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (limit v b)

theorem allowance {m : ℕ} (pos : 0<K) (words : 0<m)
    (limit : ∀ v b, cost v b ≤ brick K J) (xs : Bits) (v : R × R)
    (short : xs.length ≤ 8*m) :
    6*xs.length+3+spent act cost xs.reverse v ≤ m*nineteen K J := by
  have f := fees (act:=act) limit xs.reverse v
  rw [List.length_reverse] at f
  have budget := indexed (J:=J) pos words xs short
  rw [mul_add] at budget
  omega

theorem lookup [CommRing R] {ρ μ : R} {S : Type} {L : S → Cmd S} {entry : Drive.PC → S} {start : Bool → S}
    {stop : S} {frame : R × R → Bits} {tree : Tree} {w a b : Bits}
    (inv : ρ*μ=1) (x : R) (key : Bits)
    (link : Drive.Linked L entry start stop)
    (op : Call L entry start frame (advance μ (ρ*x)) cost)
    (r : Runs L stop w (frame (pair ρ x (nat key)) ++ a) b tree) :
    Runs L (entry .start) w (put key (frame (ρ*x,ρ) ++ a)) b
      (timed (6*key.length+3+
        spent (advance μ (ρ*x)) cost key.reverse (ρ*x,ρ)) tree) := by
  apply Drive.machine link op
  rw [walk inv]
  exact r

end BitRace.PowerClass.Stretch.Sparse.Mont

namespace BitRace.PowerClass.Stretch.Sparse.Mont
open Drive Exchange Nineteen
variable {R : Type} {K J n : ℕ}
  {act : R × R → Bool → R × R} {cost : R × R → Bool → ℕ}

/-- The key and one two-slot payload can be guarded without paying
a second full scalar multiplication. The payload length is charged as
a binary word, even when the check fails before the actual arithmetic. -/
theorem envelope {p : Tape} (hk : 16384 ≤ K) (hb : 8*K ≤ n.size)
    (clean : Clean n p) (small : width p ≤ 2) :
    8*(packet p).length+4 + 256*n.size ≤ n.size^2/400 := by
  have a := economy (d:=2) p clean (by omega)
  have h := Nat.mul_le_mul_left (2*(2+n.size)) ((max_slots p).trans small)
  have lo := Nat.mul_le_mul_right n.size (show 131072 ≤ n.size by omega)
  rw [packet_size,pow_two]
  omega

theorem under_belt (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (size : J=(n.size+K+1)/K)
    (limit : ∀ v b, cost v b ≤ brick K J) (xs : Bits) (v : R × R)
    (key : nat xs < 2^41) {t : ℕ} (paid : t ≤ n.size^2/400) :
    Belt.time K J n (6*xs.length+3+spent act cost xs.reverse v+t) ≤ 16*n.size^2/25 := by
  have sh : xs.length < 41 := (Nat.lt_size.mpr (low_bits xs)).trans_le (Nat.size_le.mpr key)
  have a := allowance (act:=act) (m:=5) (by omega : 0<K) (by decide) limit xs v (by omega)
  have room := Belt.reserve hk hb size
  apply (Belt.exact_cap hk hb size _).mpr
  intro _
  unfold Belt.residual Mux.space
  omega

end BitRace.PowerClass.Stretch.Sparse.Mont

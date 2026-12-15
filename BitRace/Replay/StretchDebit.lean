import BitRace.Replay.StretchVerdict

/-! Compare the exact clock of the verified scalar table with the
necessary number of exponent digits. Results are conditional on the
live path through the earlier filters. This is not a lower bound for
all algorithms, batched multiplication, or another cutoff. -/
namespace BitRace.PowerClass.Stretch.Sparse.Burden
open Atlas Exchange

variable {K J n t : ℕ}

def paid (K J : ℕ) (ks : List Bits) := (ks.map (Atlas.charge K J)).sum

theorem per_bit (K J : ℕ) (b : Bool) : 2*J*Mont.cycle K J ≤ Pulse.fee K J b := by
  cases b <;> simp [Pulse.fee,Pulse.ticks,add_mul,mul_assoc];omega

theorem per_key (K J : ℕ) (key : Bits) :
    key.length * (2*J*Mont.cycle K J) ≤ (key.map (Pulse.fee K J)).sum := by
  induction key with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,add_comm]
    exact Nat.add_le_add (per_bit K J b) ih

theorem quote_sound (K J : ℕ) (ks : List Bits) : quote K J ks ≤ paid K J ks := by
  induction ks with
  | nil => simp [quote,load,paid]
  | cons b bs ih =>
    rw [quote,load,add_mul,paid,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ((per_key K J b).trans ?_) ih
    exact Nat.le_add_left _ _

theorem cube_bits (ks : List Bits) (hit : n ≤ (commonOrder ks)^3) :
    n.size ≤ 6*load ks+1 := by
  apply Nat.size_le.mpr
  have hs := Nat.pow_le_pow_left (size ks).2 3
  rw [← pow_mul,show 2*load ks*3=6*load ks by omega] at hs
  exact (hit.trans hs).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem cube_floor (ks : List Bits) (large : 8*K≤n.size) (wide : n.size≤K*J)
    (hit : n ≤ commonOrder ks ^ 3) : 40*n.size^2 ≤ paid K J ks := by
  have lim : K≤load ks := by have := cube_bits ks hit;omega
  have col : 20*K*J ≤ Mont.cycle K J := by unfold Mont.cycle;rw [add_mul];omega
  calc
    _ ≤ 40*(K*J)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wide 2)
    _ = K*(2*J*(20*K*J)) := by ring
    _ ≤ quote K J ks := Nat.mul_le_mul lim (Nat.mul_le_mul_left _ col)
    _ ≤ _ := quote_sound K J ks

theorem padding (hk : 0<K) (width : J=(n.size+K+1)/K) :
    n.size+2 ≤ K*J ∧ 3*n ≤ (2^K)^J := by
  have r := Nat.mod_lt (n.size+K+1) hk
  have t := Nat.mod_add_div (n.size+K+1) K
  rw [← width] at t
  have enough : n.size+2 ≤ K*J := by omega
  refine ⟨enough,?_⟩
  have cmp := Nat.pow_le_pow_right (by decide : 0<2) enough
  rw [pow_add] at cmp
  rw [← pow_mul]
  have lower := Nat.lt_size_self n
  omega

theorem overflow (ks : List Bits) (hk : 0<K) (width : J=(n.size+K+1)/K)
    (hb : 8*K≤n.size) (live : Belt.live K J n) (hit : n ≤ (commonOrder ks)^3)
    (extra : ℕ) : n.size^2 < Belt.time K J n (paid K J ks+extra) := by
  have fit := (padding hk width).1
  have big := cube_floor ks hb (by omega : n.size≤K*J) hit
  have pos : 0<n.size^2 := pow_pos (by omega : 0<n.size) _
  rw [Belt.miss live.1,Nineteen.Mux.total,ite_eq_right live.2]
  omega

theorem residual (ks : List Bits) (hk : 0<K) (width : J=(n.size+K+1)/K)
    (hb : 8*K≤n.size) (live : Belt.live K J n)
    (within : Belt.time K J n (paid K J ks+t) ≤ 16*n.size^2/25) :
    (commonOrder ks)^3 < n := by
  by_contra! bad
  have h := overflow ks hk width hb live bad t
  omega

end BitRace.PowerClass.Stretch.Sparse.Burden

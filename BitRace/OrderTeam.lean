import BitRace.Replay.ShortSample
import BitRace.EF.Criterion

/-! Handoff to the verifier team's Source / Evidence interface.
The input bit length determines the number of tosses. There is no
test that the sampled base is prime. -/

namespace BitRace.OrderSample

open Replay EF.Criterion EF.Criterion.Window

def exponent (k b : ℕ) := (k+2) * scale k b

def routeBits (k b : ℕ) := wordLength b (exponent k b)

/-- One fixed-length leaf per word. A successful arithmetic packet must
lead to acceptance on that word. All work in finding q, projecting the
base, testing the order and screening divisors is still timed. -/
def SingleRoute (T : Tree) (k p q u : ℕ) : Prop :=
  (∀ z ∈ T.leaves, z.length = routeBits k p.size) ∧
  ∀ z ∈ T.leaves, Evidence p q 0 u (base z ^ u % p) k (scale k p.size) →
    T.accept z = true

theorem route_fits {k p q u : ℕ} (hk : 2 ≤ k) (hb : 256 ≤ p.size)
    (src : OddCredit.Source k p q u) :
    Fits p.size p u (routeBits k p.size) ∧ 2 * routeBits k p.size ≤ p.size := by
  obtain ⟨_, rep, big⟩ := src
  have b := (scale_bounds hk p.size).1
  have room := enough_log_room p.size hb
  have lower : 12 + 4 * p.size.size ≤ exponent k p.size := by
    unfold exponent
    nlinarith only [room, b, Nat.zero_le (scale k p.size)]
  have ord : 2 ^ exponent k p.size ≤ q := by
    rw [exponent, mul_comm, pow_mul]
    exact big
  refine ⟨wordLength_fit hb rep lower ord, ?_⟩
  unfold routeBits wordLength
  omega

/-- Same q and same mathematical acceptance condition as the two-word
route. Only the distribution and base construction change. -/
theorem single_packet {k p q u : ℕ} {T : Tree} (hk : 2 ≤ k)
    (hz : 4*k < 2 ^ scale k p.size) (hp : p.Prime) (hb : 256 ≤ p.size)
    (src : OddCredit.Source k p q u) (route : SingleRoute T k p q u) :
    ShortPacket p q u (routeBits k p.size) T := by
  obtain ⟨fit, _⟩ := route_fits hk hb src
  obtain ⟨hq, rep, big⟩ := src
  obtain ⟨len, accept⟩ := route
  refine ⟨hq, rep, fit, len, ?_⟩
  intro z mem horder
  have bounds := base_small (by omega : 2 ≤ p.size) ((len z mem).trans_le fit.short)
  have ex : ExactOrder p q (base z ^ u % p) := by
    apply (projection_iff hp hq rep bounds.1 bounds.2).mpr
    intro bad
    rw [power_one_iff.mpr bad, orderOf_one] at horder
    exact hq.ne_one horder.symm
  apply accept z mem
  refine ⟨hq, by simpa using rep, power_of_exact hq hp.one_lt ?_, ?_⟩
  · rw [pow_one]; exact ex
  · simpa only [Nat.zero_add, pow_one] using screen_complete hk hz (scale_fits hk p) big rep hp

theorem small_k {k b : ℕ} (hk : 2 ≤ k) (hi : k ≤ 6) (hb : 256 ≤ b) :
    4*k < 2 ^ scale k b := by
  have h := (scale_bounds hk b).1
  have le : 5 ≤ scale k b := by nlinarith
  exact lt_of_lt_of_le (show 4*k < 2^5 by omega) (Nat.pow_le_pow_right (by decide) le)

/-- The collaborator's E2 job, restricted to odd prime inputs, may have
a fixed additive cost. We never assume that composite inputs pass. -/
theorem single_profit {k p q u a : ℕ} {T : Tree}
    (hk : 2 ≤ k) (hi : k ≤ 6) (hp : p.Prime) (hb : 256 + 2*a ≤ p.size)
    (src : OddCredit.Source k p q u) (route : SingleRoute T k p q u)
    (reject : ∀ c : Bits, c.length ≤ budget p.size → T.accept c = false →
      T.time c + 2 ≤ CM.V p.size + a) :
    1 < Tree.credit (CM.U p.size) T := by
  have packet := single_packet hk (small_k hk hi (by omega : 256 ≤ p.size)) hp
    (by omega) src route
  obtain ⟨short, risk⟩ := short_spec hp (by omega) packet
  have bound (z) (hz : z ∈ T.leaves) : T.time z + 2 ≤ CM.V p.size + a := by
    obtain ⟨bad, eq⟩ := OddCredit.tail_cost hz false
    have le : z.length ≤ p.size := (short z hz).trans (Nat.sub_le _ _)
    rw [← eq]
    exact reject _ (by rw [List.length_append]; simp [budget]; nlinarith) bad
  have pays := pays_of_rare (t := T.tick) (b := p.size) (a := a)
    (by omega) short bound risk
  have credit := ((T.tick).pays_iff_credit p.size).mp pays
  rw [Tree.credit] at credit
  linarith

/-- No large-order assumption is hidden in this route predicate. -/
def Covered (T : Tree) (p : ℕ) : Prop :=
  ∃ k q u, 2 ≤ k ∧ k ≤ 6 ∧ OddCredit.Source k p q u ∧ SingleRoute T k p q u

/-- Every prime on the selected route pays strictly, with an explicit
alternative obligation for uncovered primes. The E3 proof can be supplied
separately, on the very same verification program. -/
theorem odd_F {S : Type} (P : OddPlan S) {a m : ℕ} (hm : 256 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → p % 2 = 1 →
      ∀ w : Bits, w.length ≤ budget p.size → (P.tree p).accept w = false →
        (P.tree p).time w + 2 ≤ CM.V p.size + a)
    (route : ∀ p : ℕ, p.Prime → m ≤ p.size → p % 2 = 1 →
      Covered (P.tree p) p ∨ 1 < Tree.credit (CM.U p.size) (P.tree p)) :
    ∀ b ≥ m, GenerateAll P.wrapped b := by
  intro b hb p hp hs
  subst b
  have odd := hp.eq_two_or_odd.resolve_left (by
    intro eq
    have h₂ : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by decide)
    rw [← eq] at h₂
    omega)
  rw [Tree.pays_iff_credit, OddPlan.wrapped, ite_eq_left odd, Tree.credit, sub_pos]
  rcases route p hp hb odd with ⟨k,q,u,hk,hi,src,pass⟩ | rest
  · exact single_profit hk hi hp (hm.trans hb) src pass (e2 p hp hb odd)
  · exact rest

/-- A tested numerical boundary, including the rounding in the width. -/
theorem widths_2048 :
    routeBits 2 2048 = 540 ∧ routeBits 3 2048 = 625 ∧
    routeBits 4 2048 = 668 ∧ routeBits 6 2048 = 708 := by decide

end BitRace.OrderSample

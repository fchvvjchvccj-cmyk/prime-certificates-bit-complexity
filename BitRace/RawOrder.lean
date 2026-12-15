import BitRace.MarkedOrder
import BitRace.Replay.MontGuard

/-! The high and low markers are on the physical word x. The actual
order test may use the Montgomery interpretation x/R instead. -/
namespace BitRace.Marked
open ShortOrder WordScan MontGuard

def keepWord (n x t : ℕ) := decide (¬(t = x ∨ t = x+n))

theorem keep_correct {p R x t : ℕ} (hp : p.Prime) (hc : R.Coprime p)
    (px : 0 < x) (hx : x < p) (ht : t < 2*p)
    (out : t ≡ (decode p R x)^12*x [MOD p]) :
    keepWord p x t = screen p (decode p R x) 12 := by
  have inp := represented (x := x) hp.pos hc
  have he : t ≡ (decode p R x)^13 * R [MOD p] := by
    rw [show (decode p R x)^13 * R = (decode p R x)^12*((decode p R x)*R) by ring]
    exact out.trans (inp.mul_left _)
  have iff := accurate hp px hx ht inp he
  apply Bool.eq_iff_iff.mpr
  rw [keepWord, decide_eq_true_eq, iff, ← screen_iff hp.one_lt]
  simp

namespace Core

variable {S : Type} (B : Core S)

def Raw (auth : ℕ → Bool) (R n : ℕ) :=
  (n.Prime → R.Coprime n) ∧
  ∀ z : Bits, z.length = width n.size → ∃ (l : List ℕ) (t : ℕ),
    let x := base z
    (n.Prime → Prefix.Covers n auth l ∧ t < 2*n ∧ t ≡ (decode n R x)^12*x [MOD n]) ∧
    B.yes n z = (keepWord n x t && (Prefix.test auth n (decode n R x) l).yes)

theorem of_raw {n R : ℕ} {auth : ℕ → Bool} (hb : 131072 ≤ n.size)
    (h : B.Raw auth R n) : B.Implements auth n := by
  refine ⟨(R : ZMod n)⁻¹,?_,?_⟩
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    intro eq
    have one := ZMod.coe_mul_inv_eq_one R (h.1 hp)
    rw [eq, mul_zero] at one
    exact zero_ne_one one
  intro z len
  obtain ⟨l,t,sp,ans⟩ := h.2 z len
  have room : 12 ≤ 2^height n.size := by
    apply le_trans (by decide : 12 ≤ 2^4)
    exact Nat.pow_le_pow_right (by decide) (by unfold height; omega)
  refine ⟨12,l,keepWord n (base z) t,by decide,room,fun hp => (sp hp).1,?_,ans⟩
  intro hp
  have pos : 0 < base z := lt_of_lt_of_le (by positivity) (interval z).1
  have lt : base z < n := by
    have up := (interval z).2
    rw [len] at up
    have := square_fits (n := n) (by omega)
    nlinarith
  exact keep_correct hp (h.1 hp) pos lt (sp hp).2.1 (sp hp).2.2

theorem raw_F {auth : ℕ → Bool} {a m : ℕ} (hm : 131072 + 2*a ≤ m)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → B.Deadline p a)
    (h : ∀ p : ℕ, p.Prime → m ≤ p.size → ∃ R, B.Raw auth R p) :
    ∀ b ≥ m, Replay.GenerateAll B.tree b := by
  refine B.pay_F (auth := auth) hm e2 ?_
  intro p hp hs
  obtain ⟨_,sp⟩ := h p hp hs
  exact B.of_raw (by omega) sp

end Core
end BitRace.Marked

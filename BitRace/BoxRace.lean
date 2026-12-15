import BitRace.Replay.BoxBound

/-! 用原缩放字和恢复帧，保留实际实现及核验限时条件。整段加法乘积须另行计费。 -/
namespace BitRace.AffineBox

open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Finset

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} (J : Job e d M S)

def radix (K n : ℕ) := (2^K)^Marked.MontGuard.limbs n.size K

theorem unit_radix (hp : p.Prime) (hb : 2048 ≤ p.size) (K : ℕ) :
    p.Coprime (radix K p) :=
  ((Nat.coprime_two_right.mpr (Job.no_even_prime hp hb)).pow_right K).pow_right _

/-- 大素数上至多十二个等长字会被前筛拒绝，缩放后仍成立。 -/
theorem guard_count (hp : p.Prime) (hb : 2048 ≤ p.size) {D : Finset Bits}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, Frame.reject K p (Marked.base z) = true) : D.card ≤ 12 := by
  let : Fact p.Prime := ⟨hp⟩
  let f (z : ↥D) : ZMod p := (Marked.base z.val : ZMod p)*scale K p
  have inj : Function.Injective f := by
    intro x y eq
    have h := mul_right_cancel₀ (scale_ne hp hb K) (show
      (Marked.base x.val : ZMod p)*scale K p = (Marked.base y.val : ZMod p)*scale K p from eq)
    exact Subtype.ext (Marked.injective (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
      (Frame.raw_base hb (len x.val x.property)).2 (Frame.raw_base hb (len y.val y.property)).2))
  by_contra! lt
  have eq : (Polynomial.X ^ 12 : Polynomial (ZMod p)) = 1 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro z
      have h := (Frame.rejects_exactly hp hb (len z.val z.property)).mp (bad z.val z.property)
      rw [Marked.MontGuard.decode,ZMod.natCast_zmod_val] at h
      simpa [f,scale] using orderOf_dvd_iff_pow_eq_one.mp h
    · simp [lt]
  have deg := congrArg Polynomial.natDegree eq
  simp at deg

def Implements (n : ℕ) :=
  ∀ z, reached K M n z → J.yes n z = sizeTest n (Marked.base z) (radix K n)

theorem safe (impl : ∀ n : ℕ, M ≤ n.size → Implements J n) : J.Safe := by
  intro n z hit yes
  exact checked ((impl n hit.1 z hit).symm.trans yes)

theorem total_count (hp : p.Prime) (hb : 2048 ≤ p.size) (big : M ≤ p.size)
    (impl : Implements J p) {D : Finset Bits}
    (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (fail : ∀ z ∈ D, ¬ (reached K M p z ∧ J.yes p z = true)) :
    2*p.size*D.card < 2^WordScan.width p.size := by
  let P (z : Bits) := Frame.reject K p (Marked.base z) = true
  let A := D.filter P
  let B := D.filter fun z => ¬ P z
  have small : A.card ≤ 12 :=
    guard_count hp hb (fun z h => len z (mem_filter.mp h).1) (K := K)
      (fun _ h => (mem_filter.mp h).2)
  have bad (z) (h : z ∈ B) : sizeTest p (Marked.base z) (radix K p) = false := by
    obtain ⟨hz,clear⟩ := mem_filter.mp h
    have hit : reached K M p z := ⟨big,Job.no_even_prime hp hb,len z hz,Bool.eq_false_iff.mpr clear⟩
    rw [← impl z hit]
    exact Bool.eq_false_iff.mpr fun yes => fail z hz ⟨hit,yes⟩
  have bound := few hp hb (unit_radix hp hb K) (D := B)
    (fun z h => len z (mem_filter.mp h).1) bad
  have add : A.card+B.card = D.card := card_filter_add_card_filter_not P
  have lg : 64*p.size.size ≤ p.size := log_small _ hb
  have many : 48*p.size ≤ 2^(p.size/32) := by
    refine le_trans (b := 2^(p.size.size+6)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add]
    have := Nat.lt_size_self p.size
    omega
  have up := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show p.size/32 ≤ WordScan.width p.size by unfold WordScan.width;omega)
  have ra := Nat.mul_le_mul_left (4*p.size) small
  have rb := Nat.mul_le_mul_right B.card (show 4*p.size ≤ 2^(p.size/32) by omega)
  rw [← add,mul_add]
  simp only [mul_assoc] at ra rb ⊢
  omega

theorem success (hk : 16384 ≤ K) (hm : 8*K ≤ M) (hp : p.Prime) (big : M ≤ p.size)
    (impl : Implements J p) : 2*(p.size : ℚ)*(1-((J.core hk hm).tree p).mass) < 1 := by
  let C := J.core hk hm
  let D := (C.tree p).bad
  have len (z) (h : z ∈ D) := (C.leaf p z).mp (mem_filter.mp h).1
  have fail (z) (h : z ∈ D) : ¬ (reached K M p z ∧ J.yes p z = true) := fun yes =>
    (mem_filter.mp h).2 (((C.spec p z (len z h)).2).trans ((J.core_yes hk hm big (len z h)).mpr yes))
  have count := total_count J hp (by omega) big impl len fail
  apply OrderSample.rare (u := D.card) le_rfl
  intro z hz
  rw [len z hz]
  exact Nat.size_le.mpr count

theorem generator {a : ℕ} (hk : 16384 ≤ K) (hm : 8*K+2*a ≤ M)
    (impl : ∀ p : ℕ, p.Prime → M ≤ p.size → Implements J p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a) :
    ∀ b ≥ M, GenerateAll (J.core hk (by omega)).tree b := by
  intro b hb p hp hs
  subst b
  have m : 8*K ≤ M := by omega
  let C := J.core hk m
  have risk := success J hk m hp hb (impl p hp hb)
  apply OrderSample.pays_of_rare (a := a) (by omega) _ _ risk
  · exact fun z hz => ((C.leaf p z).mp hz).trans_le (WordScan.width_small (by omega))
  · intro z hz
    have len := (C.leaf p z).mp hz
    rw [(C.clocks p z len).1]
    exact (J.exact_deadline hk m hb a).mpr (e2 p hp hb) z len

theorem frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K+2*a ≤ M)
    (impl : ∀ n : ℕ, M ≤ n.size → Implements J n)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Remaining p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Remaining n c) : D3.Frozen := by
  have m : 8*K ≤ M := by omega
  exact J.assemble (a := a) (c := c) hk m (safe J impl) (generator J hk hm (fun p _ => impl p) e2)
    (fun p hp hs => (J.exact_deadline hk m hs a).mpr (e2 p hp hs))
    (fun n hn hs => (J.exact_deadline hk m hs c).mpr (e3 n hn hs))

end BitRace.AffineBox

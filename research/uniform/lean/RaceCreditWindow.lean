import RaceCreditBridge
import LucasWindow

/-! 与第十九轮五轨窗口联编。只在真实允许并通过的分支上接收局部证据和记账。 -/
namespace BitRace.OrbitEnd.Credit
open EF.Criterion PowerClass
open LucasBatch (Recipe)
open LucasWindow (passes vote ticks)

theorem originalPrice (h K N : ℕ) :
    price h K N=Parallel.price h K N (N+2) := rfl

variable {K h n x : ℕ} {Q : Type} [NeZero h] (d : LucasSweep.Full K) (w : Mont.Ext K)
  (e : Parallel.Code h K) (F : Recipe Q h K) (j : ZMod h) (D H : ℕ)

theorem packet [Fact h.Prime] [Nontrivial (ZMod n)] {A B r : ℕ}
    (G : Degree.Piece n) (cp : n.Coprime h)
    (left : Degree.Projective.Represents G.left A (F.left (LucasBatch.select d w F D n x)))
    (right : Degree.Projective.Represents G.right B (F.right (LucasBatch.select d w F D n x)))
    (total : G.left.natDegree+G.right.natDegree=h.totient)
    (lu : IsUnit G.left.leadingCoeff) (ru : IsUnit G.right.leadingCoeff)
    (cut : Nat.gcd G.left.natDegree h.totient ∣ period n h)
    (yes : (passes d w e F D H n x && vote d w F j D n x)=true)
    (test : usable n r h=true) : Packet.Valid n r (tag n r h) :=
  ⟨(Fact.out : h.Prime),⟨LucasWindow.restricted (h:=h) d w e F j D H G cp left right total lu ru cut yes,
    fits.mp test⟩,heavy.mp⟩

omit [NeZero h] in
theorem charge (hk : 16384≤K) (big : 8*K≤n.size) (hp : 1<h)
    (yes : passes d w e F D H n x=true) (r : ℕ) {t : ℕ} {L : List Call}
    (tail : Schedule n.size L t) :
    Schedule n.size (⟨tag n r h,K,D+H⟩::L) (ticks d w e F D H n x+t) := by
  obtain ⟨eq,ok⟩ := Bool.and_eq_true _ _ |>.mp yes
  have he := of_decide_eq_true eq
  have ns := Marked.MontGuard.fits hk big
  rw [he] at ns
  have hn : n < (2^K)^D := by
    have := Nat.lt_size.mp (by omega : 0<n.size)
    omega
  have hw : n < (2^K)^(D+H) :=
    hn.trans_le (Nat.pow_le_pow_right (by positivity : 0<2^K) (Nat.le_add_right _ _))
  have lim : 0<F.rounds (LucasBatch.select d w F D n x) ∧ F.rounds (LucasBatch.select d w F D n x)<D+H :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2
  refine .next (Call.fits hp lim.1 lim.2 hw) tail ?_
  rw [ticks,ite_eq_left yes,LucasBatch.price]
  change price h K (D+H)+t ≤ _+Parallel.price h K (D+H) (D+H+2)+t
  rw [originalPrice]
  omega

end BitRace.OrbitEnd.Credit

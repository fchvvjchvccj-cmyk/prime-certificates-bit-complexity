import RaceTurnReceive

/-! 将两种指数链接入超时条件，并把制证失败数从整数区间移到等长随机字。 -/
namespace BitRace.PlusTrace.Turn
open Replay Finset

variable {p u v : ℕ} {S : Type} {P : Plan S} {c : Choice p}

theorem fallback_total (h : Solo.Split p u v) (x : ZMod p) :
    Strip.binary (Strip.binary x u) v = Strip.binary x (p-1) := by
  rw [Strip.binary_eq,Strip.binary_eq,Strip.binary_eq,←pow_mul,←Solo.split_ok h]

variable [Fact p.Prime]

theorem pair_exposed (hb : 36≤p.size) (h8 : p%8=5)
    (ht : ∀ z ∈ (P.tree p).good, ∃ H : Trace P p (pair hb h8) c z, H.loss ≤ p.size^2/32) :
    Exposed P p := ⟨_,twin hb h8,c,(twin_total hb h8).ge,ht⟩

theorem single_exposed (h : Solo.Split p u v)
    (ht : ∀ z ∈ (P.tree p).good, ∃ H : Trace P p (line h) c z, H.loss ≤ p.size^2/32) :
    Exposed P p := ⟨_,single h,c,single_le h,ht⟩

namespace Order
theorem loss {D : ℕ} (hb : 36≤p.size) (S : Finset Bits)
    (words : ∀ z ∈ S, z.length=Step.width p) (failed : ∀ z ∈ S, issue D p z=none) :
    Solo.scale p*S.card ≤ 2^Step.width p := by
  let T := (Icc 1 (2^Step.width p)).filter fun a => Step.judge p a=false
  have hm : Set.MapsTo (fun z => Duo.read z+1) (↑S) (↑T) := by
    intro z hz
    have h := Duo.bound z
    rw [words z hz] at h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _,h⟩,?_⟩
    rw [←exactHit (D:=D) (words z hz),failed z hz]
    rfl
  have hi : Set.InjOn (fun z => Duo.read z+1) (↑S) :=
    fun _ hx _ hy he => Duo.unique ((words _ hx).trans (words _ hy).symm) (Nat.add_right_cancel he)
  exact (Nat.mul_le_mul_left _ (card_le_card_of_injOn _ hm hi)).trans (Step.rate hb)

end Order
end BitRace.PlusTrace.Turn

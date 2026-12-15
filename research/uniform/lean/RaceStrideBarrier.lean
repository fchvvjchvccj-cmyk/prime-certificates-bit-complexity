import RaceStridePeriod

/-! 每六位同时在第二、第三和第六位落栈的三位算法，在受限变差下仍会超时。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Replay Finset

def cycles (b : ℕ) := (b-4)/12

def pattern {b : ℕ} (hb : 36≤b) : Grid b :=
  extra (cycles b) (by unfold cycles;omega)

theorem margin {b : ℕ} (hb : 65536≤b) :
    12*windows b^2 + tax b (pattern (by omega : 36≤b)).n + b^2/64 ≤
      total (pattern (by omega : 36≤b)) + allowance b b + b^2/32 := by
  unfold pattern
  rw [extraTotal]
  have h : windows b ≤ 3*cycles b+2 := by unfold windows cycles;omega
  have h₁ := Nat.pow_le_pow_left h 2
  have h₂ : 12*cycles b+4≤b := by unfold cycles;omega
  have h₃ := Nat.mul_le_mul_left b hb
  have h₄ := Nat.mul_le_mul_right (2*reserve b) h₂
  have h₅ := Nat.div_mul_le_self (b^2) 64
  have h₆ := Nat.mod_add_div (b^2) 32
  have h₇ := Nat.mod_lt (b^2) (by decide : 0<32)
  simp only [tax,extra,allowance]
  nlinarith only [hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,Nat.zero_le (reserve b)]

variable {S : Type} {k p : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start)=0)

def Stores (P : Plan S) (p : ℕ) (hp : p.Prime) (h8 : p%8=5) (hb : 65536≤p.size) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  let small : 36≤p.size := Nat.le_trans (by decide : 36≤65536) hb
  ∃ c : Choice p, ∀ z ∈ (P.tree p).good,
    ∃ H : Trace P p (plan small h8 (pattern small)) c z, H.loss ≤ p.size^2/64

include entry in
theorem compiled (spec : ∀ n, Step.Uniform n (P.tree n))
    (store : ∀ (n : ℕ) (hp : n.Prime) (h8 : n%8=5) (hb : 65536≤n.size), rescue n=none →
      Solo.select n=none → Stores P n hp h8 hb) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ rescue p=none ∧ Solo.select p=none ∧
      ¬(P.tree p).Pays p.size ∧
      ∃ A ⊆ (P.tree p).good, A.Nonempty ∧ 31*(P.tree p).good.card ≤ 32*A.card ∧
        ∀ z ∈ A, run k (compile e P.K false) false p z (CM.V p.size) = none ∧
          run k (compile e P.K true) true p z (CM.U p.size) = none := by
  obtain ⟨p,hl,hp,h8,hb,hr,he,hw⟩ := family L
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hs⟩ := store p hp h8 hb hr he
  have sp := original hr (spec p)
  have small : 36≤p.size := by omega
  let a := plan small h8 (pattern small)
  let t := P.tree p
  let A := t.good \ exceptions a c t
  have hm : 31*t.good.card ≤ 32*A.card := most a c (by omega) hw sp
  obtain ⟨w,hw',_⟩ := sp.reach hp
  have hg := card_pos.mpr (show t.good.Nonempty from ⟨w,hw'⟩)
  have ht (z) (hz : z ∈ A) : floorCost p.size ≤ t.time z := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    obtain ⟨H,hc⟩ := hs z h₁
    have hw := cost H h₁ h₂
    have hh := margin hb
    unfold floorCost t
    omega
  have hu := strict hb
  refine ⟨p,hl,hp,hr,he,?_,A,sdiff_subset,card_pos.mp (by omega),hm,?_⟩
  · rw [sp.cancel,not_lt]
    have h₁ := Nat.mul_lt_mul_of_pos_right hu hg
    have h₂ := Nat.mul_le_mul_right (floorCost p.size) hm
    have hh : CM.U p.size*t.good.card ≤ A.card*floorCost p.size := by
      nlinarith only [h₁,h₂]
    apply hh.trans
    calc
      _ = ∑ _ ∈ A, floorCost p.size := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ z ∈ A, t.cost z := sum_le_sum fun z hz => (ht z hz).trans (Nat.le_add_right _ _)
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans (filter_subset _ _))
  intro z hz
  have hv := CM.V_le_U p.size
  have htime : floorCost p.size ≤ (P.tree p).time z := ht z hz
  rw [P.ver_fuel e entry,P.gen_fuel e entry p (mem_filter.mp (mem_sdiff.mp hz).1).1]
  unfold Tree.cost
  constructor <;> exact ite_eq_right (by omega)

end BitRace.PlusTrace.Turn.Stride

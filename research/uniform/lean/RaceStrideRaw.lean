import RaceStridePeak

/-! 累加各段的栈高费用，只在同一条执行路径上求和。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Finset Replay
variable {p : ℕ} {S : Type} {P : Plan S} {z : Bits} {c : Choice p}
  [Fact p.Prime] {hb : 36≤p.size} {h8 : p%8=5}

def debit (b : ℕ) := 6*b+112+16*reserve b

theorem expandCost (H : Expanded P p hb h8 c z) (hg : z ∈ (P.tree p).good)
    (hr : z ∉ exceptions (plan hb h8 (thirds hb)) c (P.tree p)) :
    288*cycles p.size^2 ≤ (P.tree p).time z + 2*cycles p.size*debit p.size := by
  have step (n : ℕ) (hn : n ≤ 2*cycles p.size) :
      8*(∑ i ∈ range n, 2*gain (sixths hb) (i+1)) ≤ H.cut n + n*debit p.size := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := perPair H hg hr (i:=n) hn
      have h := ih (by omega)
      rw [sum_range_succ,Nat.succ_mul n]
      unfold debit at *
      omega
  have hc : 8*total (sixths hb) ≤ H.cut (2*cycles p.size)+2*cycles p.size*debit p.size :=
    step _ le_rfl
  unfold sixths at hc
  rw [regularTotal] at hc
  have := H.last
  omega

theorem rawFloor {b : ℕ} (hb : 65536≤b) :
    floorCost b + 2*cycles b*debit b ≤ 288*cycles b^2 := by
  have hm := Solo.log_control (by omega : 192≤b/128)
  have hl : b.size≤(b/128).size+7 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self (b/128)
    omega
  have hd : 2*debit b ≤ 13*b := by unfold debit reserve;omega
  have hk : b ≤ 12*cycles b+15 := by unfold cycles;omega
  have hw : windows b ≤ 3*cycles b+2 := by unfold windows cycles;omega
  have hj : 100≤cycles b := by unfold cycles;omega
  have h₁ := Nat.mul_le_mul_left (cycles b) hd
  have h₂ := Nat.mul_le_mul_left (13*cycles b) hk
  have h₃ := Nat.pow_le_pow_left hw 2
  have h₄ := Nat.mul_le_mul_left (cycles b) hj
  have h₅ : floorCost b ≤ 12*windows b^2 := by unfold floorCost;omega
  nlinarith only [h₁,h₂,h₃,h₄,h₅,hj]

section Machine
variable {Y : Type} {k : ℕ} (P : Plan Y) (e : Addr Y ≃ Fin (k+1))
    (entry : e (active P.start)=0)

def KeepsRaw (P : Plan Y) (p : ℕ) (hp : p.Prime) (h8 : p%8=5) (hb : 65536≤p.size) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  let small : 36≤p.size := Nat.le_trans (by decide : 36≤65536) hb
  ∃ c : Choice p, ∀ z ∈ (P.tree p).good,
    Nonempty (Expanded P p small h8 c z)

include entry in
theorem rawCompiled (spec : ∀ n, Step.Uniform n (P.tree n))
    (store : ∀ (n : ℕ) (hp : n.Prime) (h8 : n%8=5) (hb : 65536≤n.size), rescue n=none →
      Solo.select n=none → KeepsRaw P n hp h8 hb) (L : ℕ) :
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
  let a := plan small h8 (thirds small)
  let t := P.tree p
  let A := t.good \ exceptions a c t
  have hm : 31*t.good.card ≤ 32*A.card := most a c (by omega) hw sp
  obtain ⟨w,hw',_⟩ := sp.reach hp
  have hg := card_pos.mpr (show t.good.Nonempty from ⟨w,hw'⟩)
  have ht (z) (hz : z ∈ A) : floorCost p.size ≤ t.time z := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    obtain ⟨H⟩ := hs z h₁
    have hw := expandCost H h₁ h₂
    have hh := rawFloor hb
    unfold t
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

end Machine
end BitRace.PlusTrace.Turn.Stride

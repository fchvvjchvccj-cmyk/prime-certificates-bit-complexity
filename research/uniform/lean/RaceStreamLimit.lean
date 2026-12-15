import RaceStreamSweep

/-! 取通信预算允许的最多扫描趟数，给出三次下界，并单列七趟即超时的门槛。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Step Replay Finset

def quota (b s : ℕ) := b/12/s

theorem fits (b s : ℕ) : s*quota b s≤b/12 := Nat.mul_div_le _ _

theorem cubic {b s : ℕ} (hb : 65536≤b) (hs : 0<s) :
    b^3 ≤ 114*s*due b (quota b s) := by
  have h : b ≤ 19*blocks b := by unfold blocks;omega
  have hl : b ≤ 12*(s*(quota b s+1)) := by
    have hm := Nat.mod_lt (b/12) hs
    have hr := Nat.mod_add_div (b/12) s
    unfold quota
    rw [Nat.mul_succ]
    omega
  calc
    b^3 = b*b*b := by ring
    _ ≤ 19*blocks b * (12*(s*(quota b s+1))) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h hl)
    _ = _ := by unfold due;ring

theorem threshold {b q : ℕ} (hb : 65536≤b) (hq : 6≤q) :
    floorCost b ≤ due b q := by
  have hw : 4*windows b≤b := by unfold windows;omega
  have hk : b≤18*blocks b+17 := by unfold blocks;omega
  have hd : floorCost b≤12*windows b^2 := by unfold floorCost;omega
  have ht : 7≤q+1 := by omega
  apply le_trans _ (Nat.mul_le_mul_left (blocks b) (Nat.mul_le_mul_right (2*b) ht))
  nlinarith only [hd,Nat.pow_le_pow_left hw 2,Nat.mul_le_mul_left b hk,
    Nat.mul_le_mul_left b hb]

variable {p s : ℕ} {Y : Type} {k : ℕ} (P : Plan Y) (e : Addr Y ≃ Fin (k+1))
    (entry : e (active P.start)=0)

def Scans (P : Plan Y) (p s : ℕ) (hp : p.Prime) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  Nonempty (Chain P p s (quota p.size s))

include entry in
theorem compiled (hs : 0<s) (spec : ∀ n, Step.Uniform n (P.tree n))
    (store : ∀ n : ℕ, ∀ hp : n.Prime, n%8=5 → 65536≤n.size → rescue n=none →
      Solo.select n=none → Scans P n s hp) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ rescue p=none ∧ Solo.select p=none ∧
      ¬(P.tree p).Pays p.size ∧
      ∃ A ⊆ (P.tree p).good, A.Nonempty ∧ 31*(P.tree p).good.card ≤ 32*A.card ∧
        ∀ z ∈ A, p.size^3 ≤ 114*s*(P.tree p).time z ∧
          run k (compile e P.K false) false p z (CM.V p.size) = none ∧
          run k (compile e P.K true) true p z (CM.U p.size) = none := by
  obtain ⟨p,hl,hp,h8,hb,hr,he,hw⟩ := family (L+72*s)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨H⟩ := store p hp h8 hb hr he
  have sp := original hr (spec p)
  obtain ⟨A,sub,hm,ht⟩ := paths H (fits _ _) hb hw sp
  have hq : 6≤quota p.size s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hh := threshold hb hq
  obtain ⟨w,hw',_⟩ := sp.reach hp
  have hg := card_pos.mpr (show (P.tree p).good.Nonempty from ⟨w,hw'⟩)
  have hu := strict hb
  refine ⟨p,by omega,hp,hr,he,?_,A,sub,card_pos.mp (by omega),hm,?_⟩
  · rw [sp.cancel,not_lt]
    have h₁ := Nat.mul_lt_mul_of_pos_right hu hg
    have h₂ := Nat.mul_le_mul_right (floorCost p.size) hm
    calc
      _ ≤ A.card*floorCost p.size := by nlinarith only [h₁,h₂]
      _ = ∑ _ ∈ A, floorCost p.size := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ z ∈ A, (P.tree p).cost z := sum_le_sum fun z hz =>
        (hh.trans (ht z hz)).trans (Nat.le_add_right _ _)
      _ ≤ _ := sum_le_sum_of_subset (sub.trans (filter_subset _ _))
  intro z hz
  refine ⟨(cubic hb hs).trans (Nat.mul_le_mul_left _ (ht z hz)),?_⟩
  have hv := CM.V_le_U p.size
  have htime := hh.trans (ht z hz)
  rw [P.ver_fuel e entry,P.gen_fuel e entry p (mem_filter.mp (sub hz)).1]
  unfold Tree.cost
  constructor <;> exact ite_eq_right (by omega)

end BitRace.PlusTrace.Turn.Stream

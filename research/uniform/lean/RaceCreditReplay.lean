import RaceCreditLimit

/-! 仅排除每一份贡献都需要独立、完整 Parallel.run 调用的重放路径。
    允许制证字选择不同的次数、块宽和模数表。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace PlusTrace.Turn Replay Finset

def Serial (b t : ℕ) := ∃ (d : ℕ) (L : List Call),
  0<d ∧ Schedule b L t ∧ b*d≤paid L

theorem exceeds {b t : ℕ} (hb : 65≤b) (h : Serial b t) :
    budget b<t ∧ CM.U b<t := by
  obtain ⟨d,L,hd,path,need⟩ := h
  have hl := path.fullCost need
  have hm : 48*b^2≤t := (Nat.mul_le_mul_right (b^2) (by omega : 48≤48*d)).trans hl
  have hu := CM.U_upper b
  have hv := Nat.div_mul_le_self (16*b^2) 25
  unfold budget
  have hp := Nat.mul_le_mul_left b hb
  constructor <;> nlinarith only [hm,hu,hv,hp,hb]

variable {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entryPC : e (active P.start)=0)

include entryPC in
theorem compiled (spec : ∀ n, Step.Uniform n (P.tree n))
    (route : ∀ n : ℕ, n.Prime → n%8=5 → 65536≤n.size → Step.rescue n=none →
      Solo.select n=none → ∀ z ∈ (P.tree n).good, Serial n.size ((P.tree n).time z)) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ Step.rescue p=none ∧ Solo.select p=none ∧
      (P.tree p).good.Nonempty ∧ ¬(P.tree p).Pays p.size ∧
      ∀ z ∈ (P.tree p).good, budget p.size < (P.tree p).time z ∧
        run k (compile e P.K false) false p z (CM.V p.size) = none ∧
        run k (compile e P.K true) true p z (CM.U p.size) = none := by
  obtain ⟨p,hl,hp,h8,hb,hr,he,_⟩ := family L
  let : Fact p.Prime := ⟨hp⟩
  have sp := Step.original hr (spec p)
  obtain ⟨w,hw,_⟩ := sp.reach hp
  have ht := fun z hz => exceeds (by omega : 65≤p.size) (route p hp h8 hb hr he z hz)
  refine ⟨p,hl,hp,hr,he,⟨w,hw⟩,?_,?_⟩
  · rw [sp.cancel,not_lt]
    calc
      _ = ∑ _ ∈ (P.tree p).good, CM.U p.size := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ z ∈ (P.tree p).good, (P.tree p).cost z := sum_le_sum fun z hz =>
        (ht z hz).2.le.trans (Nat.le_add_right _ _)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  intro z hz
  obtain ⟨hc,hu⟩ := ht z hz
  have hv := CM.V_le_U p.size
  refine ⟨hc,?_⟩
  rw [P.ver_fuel e entryPC,P.gen_fuel e entryPC p (mem_filter.mp hz).1]
  unfold Tree.cost
  constructor <;> exact ite_eq_right (by omega)

end BitRace.OrbitEnd.Credit

import RaceTurnLimit

/-! 在两种排程中，若高度变差和省略的总额度小，就有一大批成功叶跨过两个时限。 -/
namespace BitRace.PlusTrace.Turn
open Step Replay Finset

set_option maxHeartbeats 800000 in
theorem family (L : ℕ) : ∃ p : ℕ, L<p.size ∧ p.Prime ∧ p%8=5 ∧ 65536≤p.size ∧
    rescue p=none ∧ Solo.select p=none ∧ Fold.pick p=p.size-1 := by
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (2^(L+65536))
    (by decide : 24*1031^2≠0) (by decide : Nat.Coprime (1+4*1031^2) (24*1031^2))
  have hb := Nat.lt_size.mpr hp.le
  have h8 : p%8=5 := hm.of_dvd (by decide : 8 ∣ 24*1031^2)
  have h3 : p%3=2 := hm.of_dvd (by decide : 3 ∣ 24*1031^2)
  have hd : p ≡ 1 [MOD 1031^2] :=
    (hm.of_dvd (by decide : 1031^2 ∣ 24*1031^2)).trans (by decide)
  have hn := blocked ((Nat.modEq_iff_dvd' pr.one_lt.le).mp hd.symm)
  have hr : rescue p=none := by simp [rescue,show ¬p%4=3 by omega]
  have hs : Solo.select p=none := by
    have h₁ : Solo.admit p (Solo.dyadic p)=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have h := (Solo.admit_iff.mp hh).1.divides
      change 2^((p.size+2)/3-1+1) ∣ p-1 at h
      have he : 8 ∣ p-1 := (pow_dvd_pow 2 (show 3≤(p.size+2)/3-1+1 by omega)).trans h
      omega
    have h₂ : Solo.admit p (Solo.triadic p)=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      have h := (Solo.admit_iff.mp hh).1.divides
      change 3^((2*p.size+8)/9-1+1) ∣ p-1 at h
      have he : 3 ∣ p-1 := (dvd_pow_self 3 (Nat.succ_ne_zero ((2*p.size+8)/9-1))).trans h
      omega
    have h₃ : Solo.admit p (Solo.head p)=false :=
      Bool.eq_false_iff.mpr (fun h => hn (Solo.admit_iff.mp h).1.prime)
    simp [Solo.select,h₁,h₂,h₃]
  exact ⟨p,by omega,pr,h8,by omega,hr,hs,full (by omega) hs⟩


variable {S : Type} {k p : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start)=0)

def Exposed (P : Plan S) (p : ℕ) : Prop :=
  ∃ (a : Profile p) (W : Target a) (c : Choice p),
    12*windows p.size^2 ≤ W.total ∧
    ∀ z ∈ (P.tree p).good, ∃ H : Trace P p a c z, H.loss ≤ p.size^2/32

include entry in
theorem compiled (spec : ∀ n, Step.Uniform n (P.tree n))
    (store : ∀ n : ℕ, n.Prime → n%8=5 → 65536≤n.size → rescue n=none →
      Solo.select n=none → Exposed P n) (L : ℕ) :
    ∃ p : ℕ, L<p.size ∧ p.Prime ∧ rescue p=none ∧ Solo.select p=none ∧
      ¬(P.tree p).Pays p.size ∧
      ∃ A ⊆ (P.tree p).good, A.Nonempty ∧ 31*(P.tree p).good.card ≤ 32*A.card ∧
        ∀ z ∈ A, run k (compile e P.K false) false p z (CM.V p.size) = none ∧
          run k (compile e P.K true) true p z (CM.U p.size) = none := by
  obtain ⟨p,hl,hp,h8,hb,hr,he,hw⟩ := family L
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,W,c,hd,hs⟩ := store p hp h8 hb hr he
  have sp := original hr (spec p)
  let t := P.tree p
  let A := t.good \ exceptions a c t
  have hm : 31*t.good.card ≤ 32*A.card := most a c (by omega) hw sp
  obtain ⟨w,hw',_⟩ := sp.reach hp
  have hg := card_pos.mpr (show t.good.Nonempty from ⟨w,hw'⟩)
  have ht (z) (hz : z ∈ A) : floorCost p.size ≤ t.time z := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    obtain ⟨H,hc⟩ := hs z h₁
    exact lower W hd H h₁ h₂ hc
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

end BitRace.PlusTrace.Turn

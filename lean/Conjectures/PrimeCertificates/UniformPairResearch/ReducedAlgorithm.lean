import Conjectures.PrimeCertificates.UniformPairResearch.ShortTest
import Conjectures.PrimeCertificates.UniformPairResearch.DirectRow
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Program

namespace UniformPair.Reduced

open Finset

/-- 依次枚举素数底数，避免先把所有模数或所有平移量存成表。 -/
def scanPowers (n B L : ℕ) : Bool :=
  scan (fun l =>
    if l.Prime then
      let r := peak B l
      if L ≤ r then scan (rowCheck n r) (shifts n.size r) 0 else true
    else true) (B-1) 2

theorem scanPowers_spec {n : ℕ} (hn : 2 ≤ n) (B L : ℕ) :
    scanPowers n B L = true ↔
      ∀ r ∈ peaks B, L ≤ r → ∀ i < shifts n.size r, Congruence n r i := by
  unfold scanPowers
  rw [scan_spec]
  constructor
  · intro h r hr le i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
    obtain ⟨mem,pr⟩ := mem_filter.mp hl
    obtain ⟨lo,up⟩ := mem_Icc.mp mem
    have s := h l lo (by omega)
    simp only [ite_eq_left pr,ite_eq_left le,scan_spec] at s
    exact (rowCheck_spec hn (peak_spec pr up).1 i).mp (s i (by omega) (by omega))
  · intro h l lo up
    have le : l ≤ B := by omega
    split
    · rename_i pr
      dsimp only
      split
      · rename_i ge
        have mem : peak B l ∈ peaks B := mem_image.mpr
          ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,le⟩,pr⟩,rfl⟩
        rw [scan_spec]
        intro i _ hi
        exact (rowCheck_spec hn (peak_spec pr le).1 i).mpr
          (h _ mem ge i (by omega))
      · rfl
    · rfl

def rowTest (n : ℕ) := scanPowers n (radius n.size) (side n.size * side n.size)

theorem rowTest_spec {n : ℕ} (hn : 2 ≤ n) : rowTest n = true ↔
    ∀ r ∈ moduli n.size, ∀ i < shifts n.size r, Congruence n r i := by
  rw [rowTest,scanPowers_spec hn]
  simp only [moduli,mem_filter,and_imp]

def isPrime (n : ℕ) : Bool :=
  let l := radius n.size
  if n < 2 then false
  else if scan (fun m => decide (¬m ∣ n)) (min l n.sqrt - 1) 2 then
    if n.sqrt < l then true
    else scan (fun e => !hit n e n.size 0 (n+1)) (n.size-1) 2 && rowTest n
  else false

theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  unfold isPrime
  dsimp only
  split
  · rename_i hn
    exact iff_of_false (by decide) (fun hp => hn.not_ge hp.two_le)
  · rename_i hn
    have h2 : 2 ≤ n := by omega
    have trial : scan (fun m => decide (¬m ∣ n)) (min (radius n.size) n.sqrt - 1) 2 = true ↔
        ∀ m, 2 ≤ m → m ≤ radius n.size → m ≤ n.sqrt → ¬m ∣ n := by
      simp only [scan_spec, decide_eq_true_eq]
      constructor
      · exact fun h m hm hu hs => h m hm (by omega)
      · exact fun h m hm hu => h m hm (by omega) (by omega)
    split
    · rename_i pass
      have no := trial.mp pass
      split
      · rename_i hs
        exact iff_of_true rfl (Nat.prime_def_le_sqrt.mpr
          ⟨h2, fun m hm hu => no m hm (by omega) hu⟩)
      · rename_i hs
        rw [Bool.and_eq_true, scan_spec, rowTest_spec h2, ← test_iff]
        have roots (e : ℕ) (he : 2 ≤ e) :
            (!hit n e n.size 0 (n+1)) = true ↔ (Nat.nthRoot e n)^e ≠ n := by
          have h0 : 0 < e := by omega
          rw [hit_eq (by rw [zero_pow h0.ne']; omega) _ (by omega)]
          change (!rootTest n e) = true ↔ _
          simp [← rootTest_spec h0]
        constructor
        · rintro ⟨hp,hr⟩
          refine ⟨h2, ?_, ?_, hr⟩
          · intro m hm hd
            obtain ⟨lo,hi⟩ := mem_Icc.mp hm
            exact (no m lo hi (by omega) hd).elim
          · intro e he
            obtain ⟨lo,hi⟩ := mem_Icc.mp he
            exact (roots e lo).mp (hp e lo (by omega))
        · rintro ⟨_,_,hp,hr⟩
          exact ⟨fun e lo hi => (roots e lo).mpr (hp e (mem_Icc.mpr ⟨lo, by omega⟩)), hr⟩
    · rename_i fail
      exact iff_of_false (by decide) (fun hp => fail (trial.mpr
        (fun m hm _ hu => (Nat.prime_def_le_sqrt.mp hp).2 m hm hu)))

theorem agrees (n : ℕ) : isPrime n = UniformPair.screening n := by
  apply Bool.eq_iff_iff.mpr
  rw [isPrime_spec, screening_eq, algorithm_spec]

end UniformPair.Reduced

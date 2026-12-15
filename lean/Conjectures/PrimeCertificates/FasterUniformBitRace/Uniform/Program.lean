import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Packed
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Bounds

namespace UniformPair

open Finset

/-- 与转移表相同，在命中完全幂时立即退出。 -/
def hit (n e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | t+1, lo, hi =>
    let m := (lo+hi)/2
    if m^e = n then true
    else if m^e ≤ n then hit n e t m hi else hit n e t lo m

theorem hit_eq {lo hi n e : ℕ} (hl : lo^e < n) (t : ℕ) (hu : lo ≤ hi) :
    hit n e t lo hi = hasRoot n e t lo hi := by
  have keep (k a b : ℕ) (hab : a ≤ b) (ha : a^e = n) : hasRoot n e k a b = true := by
    induction k generalizing a b with
    | zero => simp [hasRoot, ha]
    | succ k ih =>
      rw [hasRoot]
      split
      · rename_i le
        have aux := Nat.pow_le_pow_left (show a ≤ (a+b)/2 by omega) e
        exact ih _ _ (by omega) (by omega)
      · exact ih _ _ (by omega) ha
  induction t generalizing lo hi with
  | zero => simp [hit, hasRoot, hl.ne]
  | succ t ih =>
    rw [hit, hasRoot]
    split
    · rename_i eq
      rw [ite_eq_left eq.le, keep _ _ _ (by omega) eq]
    · rename_i ne
      split
      · rename_i le
        exact ih (lt_of_le_of_ne le ne) (by omega)
      · exact ih hl (by omega)

def rowTest (n : ℕ) :=
  scan (fun r => scan (packedCheck n r) r 0) (limit n.size) 1

theorem rowTest_spec {n : ℕ} (hn : 2 ≤ n) : rowTest n = true ↔
    ∀ r ∈ Icc 1 (limit n.size), ∀ a < r, Congruence n r a := by
  unfold rowTest
  rw [scan_spec]
  constructor
  · intro all r hr a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    have he := (scan_spec _ _ _).mp (all r lo (by omega)) a (by omega) (by omega)
    rwa [packedCheck_eq hn lo, check_spec hn lo] at he
  · intro all r lo hi
    rw [scan_spec]
    intro a _ ha
    rw [packedCheck_eq hn lo, check_spec hn lo]
    exact all r (mem_Icc.mpr ⟨lo, by omega⟩) a (by omega)

def screening (n : ℕ) : Bool :=
  let l := limit n.size
  if n < 2 then false
  else if scan (fun m => decide (¬m ∣ n)) (min l n.sqrt - 1) 2 then
    if n.sqrt < l then true
    else scan (fun e => !hit n e n.size 0 (n+1)) (n.size-1) 2 && rowTest n
  else false

theorem screening_eq (n : ℕ) : screening n = algorithm n := by
  apply Bool.eq_iff_iff.mpr
  rw [algorithm_spec]
  unfold screening
  dsimp only
  split
  · rename_i hn
    exact iff_of_false (by decide) (fun hp => hn.not_ge hp.two_le)
  · rename_i hn
    have h2 : 2 ≤ n := by omega
    have trial : scan (fun m => decide (¬m ∣ n)) (min (limit n.size) n.sqrt - 1) 2 = true ↔
        ∀ m, 2 ≤ m → m ≤ limit n.size → m ≤ n.sqrt → ¬m ∣ n := by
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

theorem screening_target {S : Type} [Fintype S] (P : S → Many.Inst S 59) (q : S)
    (h : ∀ n : ℕ, ∃ t ≤ bitCost n.size,
      Many.Trace P t q n.bits (List.replicate 59 none) (screening n)) : Target := by
  apply target_of_trace P q
  simpa only [screening_eq] using h

end UniformPair

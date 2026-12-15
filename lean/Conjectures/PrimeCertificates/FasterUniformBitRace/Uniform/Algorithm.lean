import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Cyclic
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Pair

namespace UniformPair

open Finset

/-- 逐位缩短半开区间，只需位长次二分。 -/
def hasRoot (n e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (lo ^ e = n)
  | t+1, lo, hi =>
    let m := (lo+hi)/2
    if m ^ e ≤ n then hasRoot n e t m hi else hasRoot n e t lo m

theorem hasRoot_spec {n e t lo hi : ℕ} (he : 0 < e) (h : hi ≤ lo + 2^t) (hl : lo < hi) :
    hasRoot n e t lo hi = true ↔ ∃ x, lo ≤ x ∧ x < hi ∧ x^e = n := by
  induction t generalizing lo hi with
  | zero =>
    rw [pow_zero] at h
    rw [hasRoot, decide_eq_true_eq]
    constructor
    · exact fun hx => ⟨lo, le_rfl, hl, hx⟩
    · rintro ⟨x, hx, hy, hz⟩
      rwa [show lo = x by omega]
  | succ t ih =>
    rw [pow_succ] at h
    rw [hasRoot]
    let m := (lo+hi)/2
    split
    · rename_i le
      rw [ih (by omega) (by omega)]
      constructor
      · rintro ⟨x, hx, hy, hz⟩
        exact ⟨x, by omega, hy, hz⟩
      · rintro ⟨x, hx, hy, hz⟩
        refine ⟨x, le_of_not_gt ?_, hy, hz⟩
        intro lt
        exact (Nat.pow_lt_pow_left lt he.ne').not_ge (le.trans_eq hz.symm)
    · rename_i gt
      have ml : lo < m ∨ lo = m := by omega
      rcases ml with ml | ml
      · rw [ih (by omega) (by omega)]
        constructor
        · rintro ⟨x, hx, hy, hz⟩
          exact ⟨x, hx, by omega, hz⟩
        · rintro ⟨x, hx, hy, hz⟩
          exact ⟨x, hx, lt_of_not_ge (fun le =>
            gt ((Nat.pow_le_pow_left le e).trans_eq hz)), hz⟩
      · have bad : ¬lo ^ e ≤ n := by rw [ml]; exact gt
        have empty (t : ℕ) : hasRoot n e t lo lo = false := by
          induction t with
          | zero => simp [hasRoot, ne_of_not_le bad]
          | succ t iht =>
            rw [hasRoot]
            simp only [show (lo+lo)/2 = lo by omega, ite_eq_right bad, iht]
        change hasRoot n e t lo m = true ↔ _
        rw [← ml, empty]
        exact iff_of_false (by decide) (by
          rintro ⟨x,hx,_,hz⟩
          exact bad ((Nat.pow_le_pow_left hx e).trans_eq hz))

def rootTest (n e : ℕ) := hasRoot n e n.size 0 (n+1)

theorem rootTest_spec {n e : ℕ} (he : 0 < e) :
    rootTest n e = true ↔ (Nat.nthRoot e n)^e = n := by
  have hn : n < 2 ^ n.size := Nat.size_le.mp le_rfl
  rw [rootTest, hasRoot_spec he (by omega) (by omega)]
  constructor
  · rintro ⟨x,_,_,hx⟩
    rw [← hx, Nat.nthRoot_pow he.ne']
  · intro h
    refine ⟨_, Nat.zero_le _, Nat.lt_succ_of_le ?_, h⟩
    exact (Nat.le_self_pow he.ne' _).trans_eq h

/-- 流式检查，遇到首个失败项立即返回。 -/
def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, i => if f i then scan f t (i+1) else false

theorem scan_spec (f : ℕ → Bool) (t i : ℕ) :
    scan f t i = true ↔ ∀ j, i ≤ j → j < i+t → f j = true := by
  induction t generalizing i with
  | zero => simp [scan]; intros; omega
  | succ t ih =>
    rw [scan]
    split
    · rename_i h
      rw [ih]
      constructor
      · intro hall j hj hu
        by_cases he : j = i
        · exact he.symm ▸ h
        exact hall j (by omega) (by omega)
      · exact fun hall j hj hu => hall j (by omega) (by omega)
    · rename_i h
      exact iff_of_false (by decide) (fun hall => h (hall i le_rfl (by omega)))

def algorithm (n : ℕ) : Bool :=
  let b := n.size
  let l := limit b
  if n < 2 then false
  else if scan (fun m => decide (¬ m ∣ n)) (min l (n-1) - 1) 2 then
    if n ≤ l+1 then true
    else scan (fun e => !rootTest n e) (b-1) 2 &&
      scan (fun r => scan (check n r) r 0) l 1
  else false

theorem algorithm_spec (n : ℕ) : algorithm n = true ↔ n.Prime := by
  let l := limit n.size
  have small : scan (fun m => decide (¬m ∣ n)) (min l (n-1) - 1) 2 = true ↔
      ∀ m, 2 ≤ m → m ≤ l → m < n → ¬m ∣ n := by
    simp only [scan_spec, decide_eq_true_eq]
    constructor
    · exact fun h m hm hu hn => h m hm (by omega)
    · exact fun h m hm hu => h m hm (by omega) (by omega)
  unfold algorithm
  dsimp only
  split
  · rename_i hn
    exact iff_of_false (by decide) (fun hp => hn.not_ge hp.two_le)
  · rename_i hn
    have h2 : 2 ≤ n := by omega
    split
    · rename_i pass
      have no := small.mp pass
      split
      · rename_i short
        exact iff_of_true rfl (Nat.prime_def_lt'.mpr
          ⟨h2, fun m hm hu => no m hm (by unfold l; omega) hu⟩)
      · rw [← test_iff, Bool.and_eq_true, scan_spec, scan_spec]
        constructor
        · rintro ⟨roots, checks⟩
          refine ⟨h2, ?_, ?_, ?_⟩
          · intro m hm hd
            obtain ⟨lo,hi⟩ := mem_Icc.mp hm
            exact le_antisymm (Nat.le_of_dvd (by omega) hd)
              (le_of_not_gt (fun lt => no m lo hi lt hd))
          · intro e he heq
            obtain ⟨lo,hi⟩ := mem_Icc.mp he
            have h := roots e lo (by omega)
            simp [(rootTest_spec (by omega : 0 < e)).mpr heq] at h
          · intro r hr a ha
            obtain ⟨lo,hi⟩ := mem_Icc.mp hr
            exact (check_spec h2 lo a).mp
              ((scan_spec _ _ _).mp (checks r lo (by omega)) a (by omega) (by omega))
        · rintro ⟨_,_,roots,checks⟩
          constructor
          · intro e he hu
            have h := mt (rootTest_spec (n := n) (by omega : 0 < e)).mp
              (roots e (mem_Icc.mpr ⟨he, by omega⟩))
            simpa using h
          · intro r hr hu
            rw [scan_spec]
            intro a _ ha
            exact (check_spec h2 hr a).mpr
              (checks r (mem_Icc.mpr ⟨hr, by omega⟩) a (by omega))
    · rename_i fail
      exact iff_of_false (by decide) (fun hp => fail (small.mpr
        (fun m hm _ hu => (Nat.prime_def_lt'.mp hp).2 m hm hu)))

theorem target_iff_algorithm : Target ↔ Decides algorithm := by
  have eq : algorithm = primeFlag := by
    funext n
    exact Bool.eq_iff_iff.mpr (by simp [algorithm_spec, primeFlag])
  rw [eq, target_iff]

end UniformPair

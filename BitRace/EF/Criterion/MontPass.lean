import BitRace.EF.Criterion.MontDigit

/-! 正向整趟的列语义。最后一个进位不用再开一列，回程时由它补最高位。 -/

namespace BitRace.EF.Criterion.Mont

open MulDigit Sweep

variable {K x y n t m N : ℕ} {q : State K} {a d : Digit K}

private theorem mark (v : Bool) (m : ℕ) :
    decide ((v.toNat+2*m)%2=1) = v ∧ (v.toNat+2*m)/2 = m := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Bool.toNat_lt _),
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Bool.toNat_lt _), zero_add]
  simp

private theorem mark_add (m : ℕ) : (decide (m%2=1)).toNat + 2*(m/2) = m := by
  by_cases he : m%2=1 <;> simp [he] <;> omega

theorem column (hs : select q (lane K x y n t m) = (a,d)) :
    let w := send q (lane K x y n t m)
    let s := q.carry.val + t + a.val*y + d.val*n
    w.2 = lane K x y n s (q.mark.toNat+2*m) ∧
    (∀ c, select w.1 c = (a,d)) ∧
    w.1.carry.val + t/2^K + a.val*(y/2^K) + d.val*(n/2^K) = s/2^K ∧
    w.1.mark.toNat + 2*(m/2) = m ∧ w.1.prior = q.prior := by
  have h := bottom K q.carry.val t a.val y d.val n
  have hs' : select q (digit K x,digit K y,digit K n,digit K t,decide (m%2=1)) = (a,d) := hs
  let v := q.carry.val + t%2^K + a.val*(y%2^K) + d.val*(n%2^K)
  have hv : v/2^K < 2*2^K := carry_fits q a d (digit K t) (digit K y) (digit K n)
  simp only [send, lane, hs', (mark q.mark m).1]
  refine ⟨?_,fun _ => rfl,?_,mark_add m,trivial⟩
  · have h₀ : digit K v = digit K (q.carry.val + t + a.val*y + d.val*n) := Fin.ext h.1.symm
    exact congrArg (fun z => (digit K x,digit K y,digit K n,z,q.mark)) h₀
  · change v/2^K%(2*2^K) + _ + _ + _ = _
    rw [Nat.mod_eq_of_lt hv]
    exact h.2.symm

private theorem tail_small {b z N : ℕ} (hb : 0 < b) (h : z < b^(N+1)) :
    z/b < b^N := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ])

theorem pass (e : Lane K ≃ Column (width K)) (hs : select q (lane K x y n t m) = (a,d))
    (hy : y < (2^K)^N) (hn : n < (2^K)^N) (ht : t < (2^K)^N) (hm : m < 2^N) :
    let w := walk (forward e) q (rows e N x y n t m)
    let s := q.carry.val + t + a.val*y + d.val*n
    let L := q.mark.toNat + 2*m
    w.2 = rows e N x y n s L ∧ w.1.carry.val = s / (2^K)^N ∧
      w.1.mark.toNat = L / 2^N ∧ w.1.prior = q.prior := by
  induction N generalizing x y n t m q with
  | zero =>
    simp only [pow_zero] at hy hn ht hm
    simp [rows,walk,show y=0 by omega,show n=0 by omega,show t=0 by omega,show m=0 by omega]
  | succ N ih =>
    let w := send q (lane K x y n t m)
    have h₀ : forward e q (e (lane K x y n t m)) = (w.1,e w.2) := by simp [forward,w]
    obtain ⟨hc,hnext,hc',hm',hp⟩ := column hs
    obtain ⟨hr,hs₁,hs₂,hs₃⟩ := ih (x := x/2^K) (q := w.1) (hnext _)
      (tail_small (by positivity) hy) (tail_small (by positivity) hn)
      (tail_small (by positivity) ht) (tail_small (by decide) hm)
    rw [show w.1.carry.val + _ + _ + _ = _ from hc'] at hr hs₁
    rw [show w.1.mark.toNat + 2*(m/2) = m from hm'] at hr hs₂
    simp only [rows,walk,h₀]
    refine ⟨?_,?_,?_,hs₃.trans hp⟩
    · rw [hr, (mark q.mark m).2, show w.2 = _ from hc]
    · rw [pow_succ' (2^K), ← Nat.div_div_eq_div_mul]
      exact hs₁
    · rw [pow_succ' 2, ← Nat.div_div_eq_div_mul, (mark q.mark m).2]
      exact hs₂

end BitRace.EF.Criterion.Mont

import BitRace.Replay.StretchSpot

/-! A proof for all block counts, not a finite sample of executions. -/
namespace BitRace.PowerClass.Stretch.Nineteen

variable {K : ℕ}

theorem block_value (big : 152 < 2^K) {t : ℕ} (small : t ≤ 76) (n : ℕ) :
    (low K (if (low K n).val = 152 then t else 0)).val = t*bit K n := by
  change (if n % 2^K = 152 then t else 0) % 2^K = t*(if n % 2^K = 152 then 1 else 0)
  split
  · rw [Nat.mod_eq_of_lt (by omega : t < 2^K),Nat.mul_one]
  · rw [Nat.zero_mod,Nat.mul_zero]

theorem upper (big : 152 < 2^K) (J n x : ℕ) (q : Control) (phase : q.1 = false) :
    (build (feeder K) q J n x).2 =
      (fun i => b i*marked K J n,fun i => d i*marked K J n) := by
  induction J generalizing q n x with
  | zero => simp only [build,marked,Nat.mul_zero]
  | succ J ih =>
    have stage := ih (n/2^K) (x/2^K) (update K q (low K n)) rfl
    rw [build]
    change (joinBlock (fun i => low K (if q.1 then a i else if (low K n).val = 152 then b i else 0))
              (build (feeder K) (update K q (low K n)) J (n/2^K) (x/2^K)).2.1,
            joinBlock (fun i => low K (if q.1 then c i else if (low K n).val = 152 then d i else 0))
              (build (feeder K) (update K q (low K n)) J (n/2^K) (x/2^K)).2.2) = _
    rw [stage,phase]
    apply Prod.ext
    · funext i
      change (low K (if (low K n).val = 152 then b i else 0)).val +
        2^K*(b i*marked K J (n/2^K)) = b i*marked K (J+1) n
      rw [block_value big (dimensions i).2.1,marked]
      ring
    · funext i
      change (low K (if (low K n).val = 152 then d i else 0)).val +
        2^K*(d i*marked K J (n/2^K)) = d i*marked K (J+1) n
      rw [block_value big (dimensions i).2.2.2,marked]
      ring

theorem factors (big : 152 < 2^K) {J : ℕ} (pos : 0 < J) (n x : ℕ) :
    (build (feeder K) beginState J n x).2 =
      (left (extract K J n),right (extract K J n)) := by
  cases J with
  | zero => omega
  | succ J =>
    let q := update K beginState (low K n)
    have stage := upper big J (n/2^K) (x/2^K) q rfl
    rw [build]
    change (joinBlock (fun i => low K (a i)) (build (feeder K) q J (n/2^K) (x/2^K)).2.1,
      joinBlock (fun i => low K (c i)) (build (feeder K) q J (n/2^K) (x/2^K)).2.2) = _
    rw [stage]
    apply Prod.ext
    · funext i
      have m := (dimensions i).1
      change a i % 2^K + 2^K*(b i*marked K J (n/2^K)) = a i+b i*(2^K*marked K J (n/2^K))
      rw [Nat.mod_eq_of_lt (by omega : a i < 2^K),mul_left_comm]
    · funext i
      have m := (dimensions i).2.2.1
      change c i % 2^K + 2^K*(d i*marked K J (n/2^K)) = c i+d i*(2^K*marked K J (n/2^K))
      rw [Nat.mod_eq_of_lt (by omega : c i < 2^K),mul_left_comm]

end BitRace.PowerClass.Stretch.Nineteen

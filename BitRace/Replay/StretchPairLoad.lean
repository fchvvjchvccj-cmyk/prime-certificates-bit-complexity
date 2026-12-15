import BitRace.Replay.StretchPair

/-! The first block is converted by finite lookup. Every subsequent
coefficient is a copy of a single marker bit into slot zero. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Pair

variable {K J n x : ℕ}

def load (K : ℕ) : Feeder Control Slot K := fun q z _ =>
  (update K q z,
   fun i => low K (if q.1 then spike (lo z.val) i else if z.val=152 then spike 1 i else 0),
   fun i => low K (if q.1 then spike (hi z.val) i else if z.val=152 then spike 1 i else 0))

theorem step_value (big : 152 < 2^K) (i : Slot) (J n : ℕ) :
    (low K (if (low K n).val=152 then spike 1 i else 0)).val+
      2^K * spike (marked K J (n/2^K)) i = spike (marked K (J+1) n) i := by
  rw [block_value big ((spike_le 1 i).trans (by decide)),marked]
  unfold spike
  split <;> simp

theorem suffix (big : 152 < 2^K) (J n x : ℕ) (q : Control) (phase : q.1 = false) :
    (build (load K) q J n x).2 =
      (spike (marked K J n),spike (marked K J n)) := by
  induction J generalizing n x q with
  | zero =>
    have z : spike 0 = fun _ => 0 := by funext i; simp only [spike,ite_self]
    rw [build,marked,z]
  | succ J ih =>
    let q' := update K q (low K n)
    have st := ih (n/2^K) (x/2^K) q' rfl
    rw [build]
    change (joinBlock (fun i => low K (if q.1 then spike (lo (low K n).val) i else
                if (low K n).val=152 then spike 1 i else 0))
              (build (load K) q' J (n/2^K) (x/2^K)).2.1,
            joinBlock (fun i => low K (if q.1 then spike (hi (low K n).val) i else
                if (low K n).val=152 then spike 1 i else 0))
              (build (load K) q' J (n/2^K) (x/2^K)).2.2) = _
    rw [st,phase]
    exact Prod.ext (funext fun i => step_value big i J n)
      (funext fun i => step_value big i J n)

theorem first_value (big : 152 < 2^K) (i : Slot) {v : ℕ} (small : v ≤ 151) (y : ℕ) :
    (low K (spike v i)).val + 2^K*spike y i = spike (v+2^K*y) i := by
  change spike v i % 2^K + _ = _
  rw [Nat.mod_eq_of_lt ((spike_le v i).trans_lt (by omega))]
  unfold spike
  split <;> simp

theorem generated (big : 152 < 2^K) (pos : 0 < J) (n x : ℕ) :
    (build (load K) beginState J n x).2 = (spike (first K J n),spike (second K J n)) := by
  cases J with
  | zero => omega
  | succ J =>
    let q := update K beginState (low K n)
    have st := suffix big J (n/2^K) (x/2^K) q rfl
    rw [build]
    change (joinBlock (fun i => low K (spike (lo (n%2^K)) i))
              (build (load K) q J (n/2^K) (x/2^K)).2.1,
            joinBlock (fun i => low K (spike (hi (n%2^K)) i))
              (build (load K) q J (n/2^K) (x/2^K)).2.2) = _
    rw [st]
    obtain ⟨_,l,_,h⟩ := small (n%2^K)
    exact Prod.ext (funext fun i => first_value big i l (marked K J (n/2^K)))
      (funext fun i => first_value big i h (marked K J (n/2^K)))

def ready (q : Control) := q.2.1

theorem live : ready (build (load K) beginState J n x).1 = true ↔ 0 < extract K J n :=
  seen (load K) (fun _ _ _ => rfl) J n x

end BitRace.PowerClass.Stretch.Nineteen.Pair

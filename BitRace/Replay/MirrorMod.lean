import BitRace.Replay.ReadMonitor

/-! 模数是编译时常数。余数与当前位置的权重只占有限控制，不在任一栈上。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion.Sweep

abbrev Residue (m : ℕ) := ZMod m × ZMod m

variable {m K : ℕ} [NeZero K] {S R : Type} {M : S → Cmd S} {t : Tree}

def step (m : ℕ) (p : Residue m) (d : Bool) : Residue m :=
  (p.1+p.2*(d.toNat:ℕ), p.2*2)

theorem residue (n : ℕ) (p : Residue m) :
    (n.bits.foldl (step m) p).1 = p.1+p.2*(n : ZMod m) := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; simp
    obtain ⟨d,j,eq⟩ : ∃ (d : Bool) (j : ℕ), n = Nat.bit d j := by
      rcases Nat.even_or_odd n with ⟨j,h⟩|⟨j,h⟩
      · exact ⟨false,j,by simp [Nat.bit_val];omega⟩
      · exact ⟨true,j,by simp [Nat.bit_val];omega⟩
    have he := eq.trans (Nat.bit_val d j)
    have lt : j < n := by omega
    have hj : j = 0 → d = true := by cases d <;> simp_all
    rw [eq,Nat.bits_append_bit j d hj,List.foldl_cons,ih j lt,Nat.bit_val]
    simp only [step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem with_control {x : Bits} (hk : 5 ≤ K) (δ : R → Bool → R) (start : R)
    (q : R → Bool → S) (h : Runs M (q (x.foldl δ start) (long x)) [] x.reverse [] t) :
    Runs (Monitor.watch δ (fun r => panel (K := K) M (q r))) (start,.inl .first)
      x [] [] (timed (clock K x) t) := by
  exact Monitor.runs (Monitor.panel_valid M q) (route hk h)
    (.inr (by simp [Monitor.inside])) rfl

def router (m K : ℕ) [NeZero K] (M : S → Cmd S) (q : ℕ → Bool → S) :=
  Monitor.watch (step m) (fun p => panel (K := K) M (q p.1.val))

theorem dispatch [NeZero m] {n : ℕ} {q : ℕ → Bool → S} (hk : 5 ≤ K)
    (h : Runs M (q (n%m) (long n.bits)) [] n.bits.reverse [] t) :
    Runs (router m K M q) ((0,1),.inl .first) n.bits [] [] (timed (clock K n.bits) t) := by
  apply with_control hk (step m) (0,1) (fun p => q p.1.val)
  simpa [residue,ZMod.val_natCast] using h

theorem span_le (x : Bits) : span x ≤ x.length := by
  have le (d : Bool) (z : Bits) : streak d z ≤ z.length := by
    induction z with
    | nil => exact le_rfl
    | cons a xs ih => rw [streak, List.length_cons]; split <;> omega
  match x with
  | [] => exact le_rfl
  | [_] => exact le_rfl
  | _::d::xs => exact Nat.add_le_add_right (le d xs) 2

theorem clock_16 (n : ℕ) : clock 16 n.bits ≤ 2*n.size+n.size/4+2 := by
  have le := span_le n.bits
  rw [Nat.size_eq_bits_len] at le
  rw [clock,Nat.size_eq_bits_len]
  omega

end BitRace.Replay.Mirror

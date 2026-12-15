import BitRace.PrefixOrder

/-! 成功时的长消去幂。只描述请求表，不假定后端逐次执行。 -/

namespace BitRace.ShortOrder.Prefix

open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f c q : ℕ} {auth : ℕ → Bool} {l : List ℕ} {seen : Bool}

def PaidPower (n a : ℕ) (xs : List ℕ) : Prop :=
  ∃ d ∈ xs, Long n d ∧ a^d ≡ 1 [MOD n]

theorem PaidPower.cons {xs : List ℕ} (h : PaidPower n a xs) (j : ℕ) :
    PaidPower n a (j::xs) := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  exact ⟨d,List.mem_cons_of_mem _ h₁,h₂,h₃⟩

theorem finish_long (hn : 1 < n) (he : 0 < e) (hd : f ∣ e) (hf : Long n f)
    (yes : (finish n a e c seen).yes = true) :
    (seen = true ∧ Long n e) ∨ PaidPower n a (finish n a e c seen).powers := by
  have hl : Long n e := lt_of_lt_of_le hf (Nat.size_le_size (Nat.le_of_dvd he hd))
  rcases ((finish_iff hn).mp yes).1 with hs|hu
  · exact .inl ⟨hs,hl⟩
  · cases seen
    · exact .inr ⟨e,by simp [finish,withPower],hl,hu⟩
    · exact .inl ⟨rfl,hl⟩

/-- 若进入后缀时已经拥有达标的消去幂，可以不再请求。否则必须在后缀找到一个。 -/
theorem scan_long (hn : 1 < n) (he : 0 < e) (hd : f ∣ e)
    (yes : (scan auth n a l e f c seen).yes = true) :
    (seen = true ∧ Long n e) ∨ PaidPower n a (scan auth n a l e f c seen).powers := by
  induction l generalizing e f c seen with
  | nil =>
    revert yes
    rw [scan]
    split
    · exact finish_long hn he hd (by assumption)
    · split <;> intro h <;> contradiction
  | cons q l ih =>
    revert yes
    rw [scan]
    split
    · exact finish_long hn he hd (by assumption)
    split
    case isFalse => intro h; contradiction
    simp only [Binary.value,withPower,withCheck]
    split
    case isFalse => intro h; contradiction
    next ok =>
      obtain ⟨hq,hq',hf⟩ := ok
      have pos : 0 < e/q := Nat.div_pos (Nat.le_of_dvd he hq') (by omega)
      split
      next hv =>
        intro yes
        right
        rcases ih pos hf yes with h|h
        · exact ⟨e/q,List.mem_cons_self,h.2,by rw [Nat.ModEq,Nat.mod_eq_of_lt hn,hv]⟩
        · exact h.cons _
      split
      next =>
        intro yes
        have hv : f*q ∣ e := by
          simpa only [Nat.div_mul_cancel hq'] using Nat.mul_dvd_mul_right hf q
        exact (ih he hv yes).imp_right (fun h => h.cons _)
      next => intro h; contradiction

theorem long_request (yes : (test auth n a l).yes = true) :
    PaidPower n a (test auth n a l).powers := by
  revert yes
  rw [test]
  split
  next range =>
    intro yes
    exact (scan_long (by omega : 1 < n) (by omega) (one_dvd _) yes).resolve_left
      (by simp)
  next => intro h; contradiction

end BitRace.ShortOrder.Prefix

import tools.e3.DuoDensityLimit

/-! 小底数见证与判据成本分开。这里的反例族在固定小底数上已经失败，无需任何解析假设。 -/
namespace BitRace.Replay.Composite.DuoStop

open BitRace.PlusTrace
variable {n a x p m i t c M b : ℕ}
open DeepHalf LiveReuse BitRace.Marked.MontGuard
variable {q L y r v : ℕ}
open BitRace.ShortOrder BitRace.EF.Criterion

theorem small_base (h : Trap n p m) (lo : 1 < a) (up : a ≤ 1024) :
    a.Coprime n ∧ a^(n-1)%n ≠ 1 ∧ SingleLate.Miss n a := by
  have unit := Nat.Coprime.of_dvd_left (h.small a (by omega) up) h.wheel
  have no : ¬ a^(12*m) ≡ 1 [MOD p] := by
    have hm := h.pos
    have lt := (Nat.pow_le_pow_left up (12*m)).trans_lt h.huge
    exact fun e => (one_lt_pow₀ lo (by omega : 12*m ≠ 0)).ne'
      (e.eq_of_lt_of_lt lt h.prime.one_lt)
  obtain ⟨_,bad,miss⟩ := h.reduce unit no
  refine ⟨unit,fun eq => bad ?_,miss⟩
  exact (show a^(n-1) ≡ 1 [MOD n] by rw [Nat.ModEq,Nat.mod_eq_of_lt h.large];exact eq).of_dvd h.dv

theorem split_failure (h : Trap n p m) (lo : 1 < a) (up : a ≤ 1024)
    {s u : ℕ} (eq : n-1=u*2^s) :
    ∀ j ≤ s, ((a:ZMod n)^u)^(2^j) ≠ 1 ∧ ((a:ZMod n)^u)^(2^j) ≠ -1 := by
  intro j le
  rw [← pow_mul]
  apply (small_base h lo up).2.2
  rw [eq]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 le)

theorem total_bill {j : ℕ} (h : Trap n p m) (bits : n-1 < 2^(j+1)) :
    47*n.size^2 ≤ j*LucasPair.price 16384 (limbs n.size 16384) := by
  have hb := h.big
  have lo : n.size ≤ j+2 := by
    apply Nat.size_le.mpr
    rw [show j+2 = j+1+1 by omega,pow_succ]
    have : 0 < 2^(j+1) := by positivity
    omega
  have fit := (BitRace.Marked.MontGuard.layout le_rfl (show 8*16384 ≤ n.size from hb)).2.1
  exact SquarePart.Cost.rate (by omega) (by omega)

theorem simultaneous (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) (f : Octant.Target 16384) :
    ∃ n p m z, b ≤ n.size ∧ x.Coprime n ∧ Trap n p m ∧ Witness n p M (target f n) z ∧
      Octant.pick f n z = true ∧ screen n (Marked.base z) = (false,1) ∧
      (∀ a : ℕ, 1<a → a ≤ 1024 → a.Coprime n ∧ a^(n-1)%n ≠ 1 ∧ SingleLate.Miss n a) := by
  obtain ⟨n,p,m,z,sz,u,h,w,ch,_,_⟩ := selected hm b hx f
  exact ⟨n,p,m,z,sz,u,h,w,ch,(short h w).2.2,fun _ => small_base h⟩

end BitRace.Replay.Composite.DuoStop

import BitRace.Replay.OctantMass

/-! 改写标记字的低位。旧选择仍全部读入，输出字再经过五次模乘前筛。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open StackSaving LargeOrder Finset

variable {K r b n : ℕ}

structure Rewrite (K : ℕ) where
  need : ℕ
  cap : need ≤ K
  word : ℕ → Bits → Bits
  patch : Digit K → Digit K → Digit K
  len : ∀ n z, need ≤ z.length → (word n z).length = z.length
  small : ∀ n z, need ≤ z.length →
    digit K (Marked.base (word n z)) = patch (digit K n) (digit K (Marked.base z))
  high : ∀ n z, need ≤ z.length →
    Marked.base (word n z) / 2^K = Marked.base z / 2^K

theorem low_lt (z : Bits) : prepend z 0 < 2^z.length := by
  have h : (prepend z 1).size = z.length+1 := by
    change (OrderSample.base z).size = _
    rw [← Nat.size_eq_bits_len,OrderSample.base_bits]
    simp
  have lt := Nat.size_le.mp h.le
  rw [Octant.prepend_value,pow_succ] at lt
  omega

theorem split (z w : Bits) (hz : z.length = r) :
    Marked.base (z++w) / 2^(r+3) = OrderSample.base w ∧
    Marked.base (z++w) % 2^(r+3) = 8*prepend z 0+3 := by
  have h := low_lt z
  rw [hz] at h
  have sm : 8*prepend z 0+3 < 2^(r+3) := by rw [pow_add];omega
  have eq : Marked.base (z++w) = (8*prepend z 0+3)+2^(r+3)*OrderSample.base w := by
    rw [Marked.base,OrderSample.base,OrderSample.base,prepend_append,Octant.prepend_value,
      hz,pow_add]
    ring
  rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt sm,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm,zero_add]
  exact ⟨rfl,rfl⟩

theorem patch_eq {x y : ℕ} (hk : r+3 ≤ K) (same : y/2^(r+3) = x/2^(r+3)) :
    y/2^K = x/2^K ∧
    y%2^K = x%2^K - (x%2^K)%2^(r+3) + y%2^(r+3) := by
  have dvd : 2^(r+3) ∣ 2^K := pow_dvd_pow 2 hk
  have high : y/2^K = x/2^K := by
    obtain ⟨d,he⟩ := dvd
    rw [he,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,same]
  refine ⟨high,?_⟩
  have h₁ := Nat.mod_add_div y (2^K)
  have h₂ := Nat.mod_add_div y (2^(r+3))
  rw [high] at h₁
  rw [same] at h₂
  have h₃ := Nat.mod_le (x%2^K) (2^(r+3))
  rw [Nat.mod_mod_of_dvd x dvd] at h₃ ⊢
  have := Nat.mod_add_div x (2^K)
  have := Nat.mod_add_div x (2^(r+3))
  omega

abbrev Pattern (K r : ℕ) := Digit K → List.Vector Bool r

def replace (f : Pattern K r) (n : ℕ) (z : Bits) : Bits :=
  (f (digit K n)).val ++ z.drop r

theorem formula (f : Pattern K r) (n : ℕ) (z : Bits) (hz : r ≤ z.length) :
    Marked.base (replace f n z) / 2^(r+3) = Marked.base z / 2^(r+3) ∧
    Marked.base (replace f n z) % 2^(r+3) = 8*prepend (f (digit K n)).val 0+3 := by
  have h := split (z.take r) (z.drop r) (show (z.take r).length = r by simp [hz])
  rw [List.take_append_drop] at h
  have g := split _ (z.drop r) (f (digit K n)).property
  exact ⟨g.1.trans h.1.symm,g.2⟩

def set (hk : r+3 ≤ K) (f : Pattern K r) : Rewrite K where
  need := r
  cap := by omega
  word := replace f
  patch m x := digit K (x.val - x.val%2^(r+3) + (8*prepend (f m).val 0+3))
  len n z hz := by
    rw [replace,List.length_append,(f _).property,List.length_drop];omega
  small n z hz := by
    have g := formula f n z (by omega)
    have l := (patch_eq hk g.1).2
    rw [g.2] at l
    apply Fin.ext
    exact (Nat.mod_mod _ _).symm.trans (congrArg (fun u => u % 2^K) l)
  high n z hz := (patch_eq hk (formula f n z (by omega)).1).1

def goal (f : Octant.Target K) : Pattern K 3 :=
  fun m => ⟨tape 3 (f m),LargeOrder.length _⟩

theorem hit (f : Octant.Target K) (n : ℕ) (z : Bits) :
    Octant.pick f n (replace (goal f) n z) = true :=
  decide_eq_true (Octant.suffix _ _)

end BitRace.Focus

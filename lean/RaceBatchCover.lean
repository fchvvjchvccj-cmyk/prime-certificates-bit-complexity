import RaceBatchUnit

/-! 中心两侧的正负余类恰好覆盖所需区间。填充只要不碰到 n 即安全。 -/
namespace BitRace.PlusTrace.Batch
variable {n D k d e : ℕ}

def Signs (D d : ℕ) := d%D=1 ∨ d%D=D-1

theorem cover (hd : 2 ≤ D) (hk : 0 < k) (h : d < span D k) (hs : Signs D d)
    (ok : ∀ j < k, ∀ i < k,
      pairOK n (center D k j) (off D i 1) ∧ pairOK n (center D k j) (off D i (D-1))) :
    d.Coprime n := by
  let a := d/D
  let j := a/(2*k)
  have ha : a < k*(2*k) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0<D),mul_comm]
    exact h
  have hj : j < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k)).mpr ha
  have hz : d = D*a+d%D := by rw [add_comm];exact (Nat.mod_add_div _ _).symm
  have hr := Nat.mod_lt d (by omega : 0<D)
  have hb := Nat.mod_add_div a (2*k)
  rw [mul_comm (2*k)] at hb
  change a%(2*k)+j*(2*k)=a at hb
  have ht := Nat.mod_lt a (by omega : 0<2*k)
  have both (i r : ℕ) (hi : i < k) (hx : r=1 ∨ r=D-1) :
      pairOK n (center D k j) (off D i r) := by
    rcases hx with rfl|rfl
    · exact (ok _ hj _ hi).1
    · exact (ok _ hj _ hi).2
  unfold Signs at hs
  by_cases hl : a%(2*k)<k
  · let i := k-1-a%(2*k)
    have h₀ := (both i (D-d%D) (by unfold i;omega) (by omega)).1
    have he : k+j*(2*k)=a+i+1 := by unfold i;omega
    have heq : center D k j-off D i (D-d%D)=d := by
      rw [center,off,he,Nat.mul_succ,Nat.mul_add D a i]
      omega
    rwa [heq] at h₀
  · let i := a%(2*k)-k
    have h₀ := (both i (d%D) (by unfold i;omega) hs).2
    have he : k+j*(2*k)+i=a := by unfold i;omega
    have heq : center D k j+off D i (d%D)=d := by
      rw [center,off,← add_assoc,← Nat.mul_add,he,← hz]
    rwa [heq] at h₀

theorem pass (pr : n.Prime) (hd : 2 ≤ D) (hs : span D (2^e) ≤ n) :
    check n D e = true := by
  apply (check_iff pr.pos hd).mpr
  intro j hj i hi
  have h (r : ℕ) (hr : r<D) : pairOK n (center D (2^e) j) (off D i r) := by
    obtain ⟨h₁,h₂⟩ := bounds hi hj hr
    constructor <;> rw [Nat.coprime_comm,pr.coprime_iff_not_dvd] <;>
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨h _ (by omega),h _ (by omega)⟩

theorem exclude (hn : 0<n) (hd : 2 ≤ D) (ok : check n D e = true)
    (hs : Signs D d) (h : d < span D (2^e)) (hv : d ∣ n) : d=1 :=
  (Nat.coprime_self d).mp ((cover hd (by positivity) h hs ((check_iff hn hd).mp ok)).of_dvd_right hv)

theorem criterion (hn : 1<n) (hd : 2 ≤ D) (hs : span D (2^e) ≤ n)
    (hw : n < span D (2^e) ^ 2)
    (rule : ∀ d : ℕ, d.Prime → d ∣ n → Signs D d) :
    check n D e = true ↔ n.Prime := by
  refine ⟨fun ok => ?_,fun hp => pass hp hd hs⟩
  by_contra hc
  have h := Nat.minFac_sq_le_self (by omega : 0<n) hc
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd' : n.minFac < span D (2^e) := by
    by_contra! ht
    exact hw.not_ge ((Nat.pow_le_pow_left ht 2).trans h)
  exact hp.ne_one (exclude (by omega) hd ok (rule _ hp (Nat.minFac_dvd _)) hd' (Nat.minFac_dvd _))

end BitRace.PlusTrace.Batch

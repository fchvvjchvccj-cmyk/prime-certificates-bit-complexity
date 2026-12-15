import tools.e3.BlockResult

/-! 由首列唯一确定可能命中的块长，无需并行保存各路进位。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open BitRace.EF.Criterion.MulDigit
abbrev Index := Fin 360
def span (j : Index) := j.val + 2
def coef (j : Index) := 2^(span j)-1

theorem range_span (j : Index) :
    2 ≤ span j ∧ span j ≤ 361 ∧ span j*span j < 131072 := by
  unfold span
  have le : j.val+2 ≤ 361 := by omega
  exact ⟨by omega,le,(Nat.mul_le_mul le le).trans_lt (by decide)⟩

def options (v : Fin (2^16384)) :=
  Finset.univ.filter (fun j : Index => (coef j*v.val+1)%2^16384 = 0)

def first (v : Fin (2^16384)) : Index :=
  if ok : (options v).Nonempty then (options v).min' ok else 0

theorem coef_bound (j : Index) : 0 < coef j ∧ coef j < 2^16384 := by
  obtain ⟨a,b,_⟩ := range_span j
  have hi := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : span j ≤ 16384)
  have lo := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : span j ≠ 0)
  unfold coef
  omega

set_option exponentiation.threshold 16384 in
theorem chosen (hn : Odd n) (big : 131072 ≤ n.size) (j : Index)
    (hit : shape (span j) n) : first (digit 16384 n) = j := by
  let v := digit 16384 n
  have toN (i : Index) : i ∈ options v ↔ (coef i*n+1)%2^16384 = 0 := by
    simp only [options,Finset.mem_filter,Finset.mem_univ,true_and,v,digit]
    rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]
  have ok : j ∈ options v := by
    rw [toN]
    obtain ⟨u,eq⟩ := hit
    change coef j*n+1 = 2^u at eq
    rw [eq]
    apply Nat.mod_eq_zero_of_dvd
    apply pow_dvd_pow
    by_contra! lt
    have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt
    have := Nat.le_mul_of_pos_left n (coef_bound j).1
    have := Nat.lt_size.mp (show 16384 < n.size by omega)
    omega
  have choice : first v ∈ options v := by
    unfold first
    rw [dite_eq_left (show (options v).Nonempty from ⟨_,ok⟩)]
    apply Finset.min'_mem
  have same : coef (first v)*n+1 ≡ coef j*n+1 [MOD 2^16384] :=
    ((toN _).mp choice).trans ((toN _).mp ok).symm
  have cp := (Nat.coprime_two_left.mpr hn).pow_left 16384
  have eq := Nat.ModEq.cancel_right_of_coprime cp.gcd_eq_one
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) same)
  have l := (coef_bound (first v)).1
  have r := (coef_bound j).1
  have e := eq.eq_of_lt_of_lt (coef_bound _).2 (coef_bound _).2
  change first v = j
  apply Fin.ext
  unfold coef span at l r e
  have pl : 2^((first v).val+2) = (2:ℕ)^(j.val+2) := by omega
  exact Nat.add_right_cancel (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) pl)

def auto (n : ℕ) := gate (span (first (digit 16384 n))) n

theorem auto_iff (hn : Odd n) (big : 131072 ≤ n.size) :
    auto n = true ↔ ∃ h, 2 ≤ h ∧ h ≤ 361 ∧ shape h n := by
  constructor
  · intro hit
    exact ⟨_,(range_span _).1,(range_span _).2.1,gate_iff.mp hit⟩
  · rintro ⟨h,lo,hi,hit⟩
    let j : Index := ⟨h-2,by omega⟩
    have eq : span j = h := by unfold span j;simp;omega
    unfold auto
    rw [chosen hn big j (eq.symm ▸ hit),eq]
    exact gate_iff.mpr hit

end BitRace.Replay.Composite.Early

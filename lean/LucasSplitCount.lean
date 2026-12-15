import LucasSplitMerge

/-! 固定同一六次根的迹参数化及多终点的精确剩余个数。 -/
namespace LucasSplit
open BitRace.Hidden LucasSpan Finset
variable {K : Type} [Field K] {k t u v r : ℕ}

def tr (z : Kˣ) : K := ↑z + ↑(z⁻¹)

theorem reduceTr (z : Kˣ) (t : ℕ) : D (tr z) t = tr (z^t) := by
  unfold tr
  rw [sumD (Units.mul_inv z),←inv_pow]
  rfl

theorem sameTr (x y : Kˣ) (e : tr x=tr y) : x=y ∨ x=y⁻¹ := by
  unfold tr at e
  have f : ((x:K)-y)*((x:K)-↑(y⁻¹))=0 := by
    linear_combination (x:K)*e-Units.mul_inv x+Units.mul_inv y
  exact (mul_eq_zero.mp f).imp (fun h => Units.ext (sub_eq_zero.mp h))
    (fun h => Units.ext (sub_eq_zero.mp h))

theorem endpoint (z g : Kˣ) (ht : 0<t) (h : orderOf g=t*k)
    (e : z^(t*k) ≠ (z^(t*k))⁻¹) (u v : ℕ) :
    D (tr (z*g^u)) t = D (tr (z*g^v)) t ↔ u ≡ v [MOD k] := by
  have p (i : ℕ) : ((z*g^i)^t)^k=z^(t*k) := by
    rw [←pow_mul,mul_pow,←pow_mul,mul_comm i,pow_mul g,←h,pow_orderOf_eq_one,one_pow,mul_one]
  have a : orderOf (g^t)=k := by
    rw [orderOf_pow' g ht.ne',h,mul_comm t k,Nat.gcd_mul_left_left,mul_comm k t,Nat.mul_div_cancel_left _ ht]
  have m (i : ℕ) : (z*g^i)^t=z^t*(g^t)^i := by
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm i t]
  rw [reduceTr,reduceTr,←a,←pow_eq_pow_iff_modEq]
  constructor
  · intro l
    rcases sameTr _ _ l with b|b
    · rw [m,m] at b
      exact mul_left_cancel b
    · exfalso
      have w := congrArg (fun y : Kˣ => y^k) b
      change ((z*g^u)^t)^k=(((z*g^v)^t)⁻¹)^k at w
      rw [p,inv_pow,p] at w
      exact e w
  · intro l
    rw [m,m,l]

def joinMod : List ℕ → ℕ
  | [] => 1
  | d::ds => Nat.lcm d (joinMod ds)

theorem together (ks : List ℕ) (u v : ℕ) (le : u≤v) :
    (∀ k ∈ ks, u ≡ v [MOD k]) ↔ joinMod ks ∣ v-u := by
  induction ks with
  | nil => simp [joinMod]
  | cons a l ih =>
    rw [joinMod,Nat.lcm_dvd_iff,← Nat.modEq_iff_dvd' le,←ih]
    simp

theorem count (k s r : ℕ) (small : r<k) :
    ((range (k*s)).filter (fun u => u%k=r)).card=s := by
  have e : (range (k*s)).filter (fun u => u%k=r) =
      (range s).image (fun i => r+k*i) := by
    ext u
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lo,eq⟩
      refine ⟨u/k, (Nat.div_lt_iff_lt_mul (by omega : 0<k)).mpr (by rwa [mul_comm]),?_⟩
      rw [←eq,Nat.mod_add_div]
    · rintro ⟨i,lo,rfl⟩
      have h := Nat.mul_le_mul_left k lo
      rw [Nat.mul_succ] at h
      exact ⟨by omega,by simp [Nat.mod_eq_of_lt small]⟩
  rw [e,card_image_of_injective,card_range]
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<k) (Nat.add_left_cancel h)

end LucasSplit

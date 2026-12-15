import tools.e3.BlockReach

/-! 低位块和高位块的非零位计数只须区分零个、一个与多个。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}

abbrev Color := Bool × Bool

def color (x : ℕ) : Color :=
  (decide (x=0),decide (∃ i : Fin (x+1), x = 2^i.val))

theorem power : (color x).2 = true ↔ ∃ t : ℕ, x=2^t := by
  simp only [color,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t,Nat.lt_succ_of_lt Nat.lt_two_pow_self⟩,rfl⟩

def combine (u v : Color) : Color :=
  (u.1 && v.1, (u.1 && v.2) || (u.2 && v.1))

theorem split_power {a b K : ℕ} (ha : a < 2^K) :
    (∃ t : ℕ, a+2^K*b = 2^t) ↔
      (a=0 ∧ ∃ t : ℕ, b=2^t) ∨ ((∃ t : ℕ, a=2^t) ∧ b=0) := by
  have pos : 0 < (2:ℕ)^K := by positivity
  constructor
  · rintro ⟨t,ht⟩
    rcases lt_or_ge t K with small|big
    · have lt := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) small
      have zero : b=0 := by
        by_contra! ne
        have := Nat.le_mul_of_pos_right (2^K) (by omega : 0 < b)
        omega
      exact .inr ⟨⟨t,by rw [zero,mul_zero,add_zero] at ht;exact ht⟩,zero⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le big
      rw [pow_add] at ht
      have dv : 2^K ∣ a := (Nat.dvd_add_left (dvd_mul_right (2^K) b)).mp
        (by rw [ht];exact dvd_mul_right _ _)
      have z : a=0 := by
        by_contra! ne
        exact ha.not_ge (Nat.le_of_dvd (by omega) dv)
      rw [z,zero_add] at ht
      exact .inl ⟨z,j,Nat.eq_of_mul_eq_mul_left pos ht⟩
  · rintro (⟨rfl,t,rfl⟩|⟨⟨t,rfl⟩,rfl⟩)
    · exact ⟨K+t,by rw [zero_add,pow_add]⟩
    · exact ⟨t,by simp⟩

theorem split_color {a b K : ℕ} (ha : a < 2^K) :
    color (a+2^K*b) = combine (color a) (color b) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [combine,color]
  · apply Bool.eq_iff_iff.mpr
    simp only [combine,Bool.or_eq_true,Bool.and_eq_true,power]
    simpa only [color,decide_eq_true_eq,power] using split_power (b:=b) ha

abbrev ObserveState (k : ℕ) := Fin (k+1) × (Color → Color)

def next (k K : ℕ) (q : ObserveState k) (v : Fin (2^K)) : ObserveState k :=
  let x := k*v.val+q.1.val
  (⟨x/2^K,by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    have le := Nat.mul_le_mul_left k (show v.val+1 ≤ 2^K from v.isLt)
    unfold x
    have pos : 0 < (2:ℕ)^K := by positivity
    have := q.1.isLt
    rw [mul_add,mul_one] at le
    rw [add_mul,one_mul]
    omega⟩, q.2 ∘ combine (color (x%2^K)))

def finish (q : ObserveState k) := q.2 (color q.1.val)

def initial (k : ℕ) : ObserveState k := (⟨1%(k+1),Nat.mod_lt _ (by omega)⟩,id)

end BitRace.Replay.Composite.Early

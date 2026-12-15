import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Algorithm
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Simulation

namespace UniformPair

/-- 一个尺度同时容纳所有循环上限，余量也用于吸收固定开销。 -/
def scale (b : ℕ) := 256 * (b+1)^6

theorem scale_min (b : ℕ) : 256 ≤ scale b := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem scale_bits (b : ℕ) : b+1 ≤ scale b := by
  calc
    _ ≤ (b+1)^6 := Nat.le_self_pow (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

theorem scale_limit (b : ℕ) : limit b ≤ scale b := by
  have eq : limit b = 128*b*(b+1)^5 + 6 := by
    unfold limit side spanBound
    ring
  rw [eq, scale]
  have h : 0 ≤ 256*(b+1)^6 - (128*b*(b+1)^5+6 : ℤ) := by
    ring_nf
    positivity
  exact_mod_cast sub_nonneg.mp h

theorem packed_bits {b r : ℕ} (hr : r ≤ limit b) : b*r ≤ scale b ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul (by have := scale_bits b; omega) (hr.trans (scale_limit b))

/-- 预算包括装入输入、每个静态语句的循环展开、位栈操作和停机。 -/
def bitCost (b : ℕ) :=
  let D := scale b
  8*(b+1) + 181*(2*D^6)*(16384*(D^3)^2) + 1

theorem bitCost_le (b : ℕ) : bitCost b ≤ scale b ^ 18 := by
  have hl := scale_bits b
  have h := scale_min b
  unfold bitCost
  generalize scale b = d at *
  have hp : d ≤ d^12 := Nat.le_self_pow (by decide) _
  have hq : 1 ≤ d^12 := by omega
  have hx := Nat.pow_le_pow_left h 6
  calc
    _ ≤ 6000000 * d^12 := by
      dsimp only
      ring_nf
      omega
    _ ≤ d^6*d^12 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem physical_bound (b : ℕ) :
    2*(59+1+bitCost b*(8*(59+bitCost b)+5))+3 ≤ 256^38 * (b+1)^228 := by
  have eq : 256^38 * (b+1)^228 = scale b ^ 38 := by
    unfold scale
    rw [mul_pow, ← pow_mul]
  rw [eq]
  have h := scale_min b
  have hc := bitCost_le b
  generalize scale b = d at *
  have h1 : 1 ≤ d^18 := Nat.one_le_pow _ _ (by omega)
  have h2 := Nat.pow_le_pow_left h 2
  calc
    _ ≤ 2*(59+1+d^18*(8*(59+d^18)+5))+3 := by gcongr
    _ ≤ 1200*(d^18*d^18) := by
      have h3 := Nat.le_mul_of_pos_right (d^18) h1
      nlinarith
    _ ≤ d^2*(d^18*d^18) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

open Many

theorem addresses (A : Type) [Fintype A] : ∃ l : ℕ, Nonempty (Addr A ≃ Fin (l+1)) := by
  refine ⟨Fintype.card A * 2 + 2, ⟨Fintype.equivFinOfCardEq ?_⟩⟩
  simp [Addr]
  omega

/-- 在位栈轨迹已经证明的前提下，明确指定两台冻结机器的同一个时限。 -/
theorem pair_of_trace {S : Type} [Fintype S] (P : S → Inst S 59) (q : S)
    (h : ∀ n : ℕ, ∃ t ≤ bitCost n.size,
      Trace P t q n.bits (List.replicate 59 none) (algorithm n)) :
    ∃ (k : ℕ) (gen ver : Code k), ∀ n : ℕ,
      let T := 256^38 * (n.size+1)^228
      run k gen true n [] T = some (primeFlag n, [false]) ∧
      ∀ w : Bits, run k ver false n w T =
        some ((if w = [false] then primeFlag n else false), []) := by
  classical
  obtain ⟨l, ⟨f⟩⟩ := addresses (State S 59)
  let g := f.trans (Equiv.swap (f none) 0)
  have hg : g none = 0 := by simp [g]
  let p := program P q
  let s : State S 59 := .init (Fin.last 59)
  refine ⟨l, compile g p s true, compile g p s false, fun n => ?_⟩
  obtain ⟨t,ht,tr⟩ := h n
  have ok := simulate_empty q tr ht _ le_rfl
  rw [show algorithm n = primeFlag n by
    exact Bool.eq_iff_iff.mpr (by simp [primeFlag, algorithm_spec])] at ok
  exact ⟨generate g p s hg ok (physical_bound n.size), verify g p s hg ok (physical_bound n.size)⟩

theorem target_of_trace {S : Type} [Fintype S] (P : S → Inst S 59) (q : S)
    (h : ∀ n : ℕ, ∃ t ≤ bitCost n.size,
      Trace P t q n.bits (List.replicate 59 none) (algorithm n)) : Target := by
  apply target_iff_algorithm.mpr
  apply Many.polynomial
  refine ⟨S, inferInstance, 59, P, q, 256^18, 108, by positivity, ?_⟩
  intro n
  obtain ⟨t,ht,tr⟩ := h n
  refine ⟨t, ht.trans ((bitCost_le n.size).trans ?_), tr⟩
  rw [scale, mul_pow, ← pow_mul]

end UniformPair

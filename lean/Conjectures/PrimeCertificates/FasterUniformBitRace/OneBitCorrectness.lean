import Conjectures.PrimeCertificates.FasterUniformBitRace.FirstHalt

namespace BitRace.OneBit

def Z (_ : ℕ) : Finset Bits := {[]}

def weight (z : Bits) : ℚ := (1 : ℚ) / 2^z.length

def budget (b : ℕ) : ℕ := 8 * (3 + b * (6 * (b + 2) + 20))

def out (n : ℕ) (_ : Bits) : Bool × Bits := (decide n.Prime, [false])

def ans (n : ℕ) (c : Bits) : Bool × Bits :=
  (if c = [false] then decide n.Prime else false, [])

def ok (n : ℕ) := (Z n).filter (fun z => (out n z).1 = true)

/-- 分子按全部叶计费，只有分母按成功标志筛选。 -/
def G (g : ℕ → Bits → ℕ) (n : ℕ) : ℚ :=
  ((Z n).sum (fun z => weight z * (g n z : ℚ))) / ((ok n).sum weight)

variable {n p : ℕ} {z c : Bits}

theorem finite_Z (n : ℕ) : (↑(Z n) : Set Bits).Finite := (Z n).finite_toSet

theorem mem_Z : z ∈ Z n ↔ z = [] := Finset.mem_singleton

theorem zero_coins (hz : z ∈ Z n) : z.length = 0 := by
  rw [mem_Z.mp hz]
  rfl

theorem weight_nil : weight [] = 1 := by simp [weight]

theorem weight_sum (n : ℕ) : (Z n).sum weight = 1 := by
  simp [Z, weight_nil]

theorem leaves_incomparable (n : ℕ) :
    ∀ u ∈ Z n, ∀ w ∈ Z n, u <+: w → u = w :=
  fun _ hu _ hw _ => (mem_Z.mp hu).trans (mem_Z.mp hw).symm

theorem ok_prime (hp : p.Prime) : ok p = {[]} := by
  simp [ok, Z, out, hp]

theorem ok_not_prime (hn : ¬n.Prime) : ok n = ∅ := by
  simp [ok, out, hn]

theorem ok_nonempty (hp : p.Prime) : (ok p).Nonempty :=
  ⟨[], by rw [ok_prime hp]; exact Finset.mem_singleton_self _⟩

theorem cert_length (b : ℕ) :
    0 < [false].length ∧ [false].length ≤ budget b := by
  change 0 < 1 ∧ 1 ≤ 8 * (3 + b * (6 * (b + 2) + 20))
  omega

/-- 完整串相等是接受的必要条件，因而不需要对输入长度作任何假设。 -/
theorem accepts_iff : (ans n c).1 = true ↔ c = [false] ∧ n.Prime := by
  by_cases hc : c = [false] <;> simp [ans, hc]

theorem sound (n : ℕ) (c : Bits) (ha : (ans n c).1 = true) :
    n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size := by
  obtain ⟨rfl, hn⟩ := accepts_iff.mp ha
  exact ⟨hn, cert_length n.size⟩

theorem success (hz : z ∈ ok n) :
    let c := (out n z).2
    0 < c.length ∧ c.length ≤ budget n.size ∧ (ans n c).1 = true := by
  have hn : n.Prime := of_decide_eq_true (Finset.mem_filter.mp hz).2
  exact ⟨(cert_length n.size).1, (cert_length n.size).2, accepts_iff.mpr ⟨rfl, hn⟩⟩

theorem weighted_time (g : ℕ → Bits → ℕ) (n : ℕ) :
    (Z n).sum (fun z => weight z * (g n z : ℚ)) = (g n [] : ℚ) := by
  simp [Z, weight_nil]

theorem success_mass (hp : p.Prime) : (ok p).sum weight = 1 := by
  simp [ok_prime hp, weight_nil]

theorem G_eq (g : ℕ → Bits → ℕ) (hp : p.Prime) : G g p = (g p [] : ℚ) := by
  rw [G, weighted_time, success_mass hp, div_one]

variable {k h b₀ : ℕ} {gen : Code k} {ver : Code h}
  {tg : ℕ → ℕ} {tv g v : ℕ → Bits → ℕ}

/-- 冻结命题中竞速量词之前的三个合取项，起点可随 E、F 的需要增大。 -/
def Correct (gen : Code k) (ver : Code h) (b₀ : ℕ) (g v : ℕ → Bits → ℕ) : Prop :=
  65 ≤ b₀ ∧
  (∀ n, (Z n).sum weight = 1 ∧
    (∀ u ∈ Z n, ∀ w ∈ Z n, u <+: w → u = w) ∧
    (∀ z ∈ Z n,
      run k gen true n z (g n z) = some (out n z) ∧
      run k gen true n z (g n z - 1) = none) ∧
    (n.Prime → (ok n).Nonempty) ∧
    (∀ z ∈ ok n, let c := (out n z).2
      0 < c.length ∧ c.length ≤ budget n.size ∧ (ans n c).1 = true)) ∧
  (∀ n c, run h ver false n c (v n c) = some (ans n c) ∧
    run h ver false n c (v n c - 1) = none ∧
    ((ans n c).1 = true → n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size))

def Bounds (tg : ℕ → ℕ) (tv g v : ℕ → Bits → ℕ) : Prop :=
  (∀ n, g n [] ≤ tg n) ∧ ∀ n c, v n c ≤ tv n c

theorem Bounds.G_le (H : Bounds tg tv g v) (hp : p.Prime) : G g p ≤ (tg p : ℚ) := by
  rw [G_eq g hp]
  exact_mod_cast H.1 p

theorem Bounds.G_lt_rat (H : Bounds tg tv g v) (hp : p.Prime) {limit : ℚ}
    (lt : (tg p : ℚ) < limit) : G g p < limit :=
  lt_of_le_of_lt (H.G_le hp) lt

theorem Bounds.G_lt (H : Bounds tg tv g v) (hp : p.Prime) {limit : ℕ}
    (lt : tg p < limit) : G g p < (limit : ℚ) :=
  H.G_lt_rat hp (by exact_mod_cast lt)

theorem Bounds.v_lt (H : Bounds tg tv g v) {limit : ℕ}
    (lt : tv n c < limit) : v n c < limit :=
  lt_of_le_of_lt (H.2 n c) lt

/-- 用 D2 的两个运行等式提取同一对程序的首次停机时间。 -/
theorem reduction (hb : 65 ≤ b₀)
    (hg : ∀ n, run k gen true n [] (tg n) = some (decide n.Prime, [false]))
    (hv : ∀ n c, run h ver false n c (tv n c) =
      some ((if c = [false] then decide n.Prime else false), [])) :
    ∃ g v : ℕ → Bits → ℕ, Correct gen ver b₀ g v ∧ Bounds tg tv g v := by
  obtain ⟨g, gr, gb⟩ := exists_generator_times gen Z out (fun n _ => tg n) (by
    intro n z hz
    rw [mem_Z.mp hz]
    exact hg n)
  obtain ⟨v, vr, vb⟩ := exists_verifier_times ver ans tv hv
  refine ⟨g, v, ⟨hb, ?_, ?_⟩, fun n => gb n [] (mem_Z.mpr rfl), vb⟩
  · exact fun n => ⟨weight_sum n, leaves_incomparable n, gr n, ok_nonempty,
      fun _ hz => success hz⟩
  · exact fun n c => ⟨(vr n c).1, (vr n c).2, sound n c⟩

/-- 即使给出不同的上界，叶上的生成时间和所有核验时间也由固定程序唯一决定。 -/
theorem Correct.unique_times {b₁ : ℕ} {g' v' : ℕ → Bits → ℕ}
    (H : Correct gen ver b₀ g v) (H' : Correct gen ver b₁ g' v') :
    (∀ n, g n [] = g' n []) ∧ v = v' := by
  constructor
  · intro n
    have a := (H.2.1 n).2.2.1 [] (mem_Z.mpr rfl)
    have b := (H'.2.1 n).2.2.1 [] (mem_Z.mpr rfl)
    exact (first_halt_unique a.1 a.2 b.1 b.2).1
  · funext n c
    have a := H.2.2 n c
    have b := H'.2.2 n c
    exact (first_halt_unique a.1 a.2.1 b.1 b.2.1).1

end BitRace.OneBit

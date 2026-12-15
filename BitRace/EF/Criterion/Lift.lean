import BitRace.EF.Criterion.SharedBudget

/-! 左边保留的阶若已覆盖右边的所有素因子，便可整段提升。
    此时末端的互素证据直接沿用，无需计算右侧幂或合并差值。 -/

namespace BitRace.EF.Criterion.Shared

open LargeOrder Binary

variable {n a q s d l c : ℕ} {v : Result} {k : Bool}

def Supported (l d : ℕ) := ∀ q : ℕ, q.Prime → q ∣ d → q ∣ l

theorem support_of_dvd {r : ℕ} (hd : d ∣ l^r) : Supported l d :=
  fun _ hq h => hq.dvd_of_dvd_pow (h.trans hd)

theorem lift_tracks (h : Tracks n (a^d) l l c) (hs : Supported l d) :
    Tracks n a (l*d) (l*d) c := by
  refine ⟨?_,h.paid,?_⟩
  · rw [mul_comm,pow_mul]
    exact h.unit
  intro hc p hp hd
  have hl := (hp.dvd_mul.mp hd).elim id (hs p hp)
  rw [mul_comm l,Nat.mul_div_assoc d hl,pow_mul]
  exact h.forces hc p hp hl

def rise (v : Result) (d j : ℕ) : Result := ⟨v.ok,v.e*d,v.c,j+v.powers,v.products⟩

theorem lift_good {m : ℕ} (h : Good n (a^d) m v) (hs : Supported v.e d) (j : ℕ) :
    Good n a (m*d) (rise v d j) := by
  rw [Good]
  refine ⟨mul_dvd_mul h.1 (dvd_refl _),?_,fun ho => lift_tracks (h.2.2 ho) hs⟩
  rw [mul_comm m,pow_mul]
  exact h.2.1

def rung (n x q j : ℕ) (v : Result) : Result :=
  if v.e = 1 then ⟨v.ok,q,(x+n-1)%n,j+v.powers,v.products⟩
  else rise v q j

theorem rung_good (hn : 1 < n) (ha : 0 < a) (hq : q.Prime)
    (hne : a%n ≠ 1) (h : Good n (a^q) (q^s) v) (j : ℕ) :
    Good n a (q^s*q) (rung n (a%n) q j v) := by
  rw [rung]
  split
  next he =>
    refine ⟨dvd_mul_left _ _,?_,?_⟩
    · rw [mul_comm (q^s),pow_mul]
      exact h.2.1
    intro ho
    have ht : a^q ≡ 1 [MOD n] := by
      have hu := (h.2.2 ho).unit
      rwa [he,pow_one] at hu
    exact (leaf_result (k := true) hn ha hq hne (fun _ => ht)).2.2 rfl
  next he =>
    apply lift_good h
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hq).mp h.1
    have hp : i ≠ 0 := by intro h₀; rw [h₀,pow_zero] at hi; contradiction
    intro p hp' hd
    rw [(Nat.prime_dvd_prime_iff_eq hp' hq).mp hd,hi]
    exact dvd_pow_self _ hp

/-- 参数 s 对应整段 q^(s+1)。遇到 1 提前停止，已知标志允许省去最后一幂。 -/
def climb (n x q : ℕ) (k : Bool) : ℕ → Result
  | 0 => if x = 1 then done else leaf n x q k
  | s+1 =>
    if x = 1 then done else
    let y := compute n x q
    rung n x q y.2 (climb n y.1 q k s)

theorem climb_good (hn : 1 < n) (ha : 0 < a) (hq : q.Prime)
    (h : k = true → a^(q^(s+1)) ≡ 1 [MOD n]) :
    Good n a (q^(s+1)) (climb n (a%n) q k s) := by
  induction s generalizing a with
  | zero => simpa only [solve,mass,climb,Nat.zero_add,pow_one] using
      (solve_spec (T := .atom q) hq hn ha (k := k) (by simpa only [mass,Nat.zero_add,pow_one] using h))
  | succ s ih =>
    rw [climb]
    split
    next h₁ => exact trivial_result hn h₁ _
    next h₁ =>
      have hh := ih (a := a^q) (by positivity) (by rw [← pow_mul,← pow_succ']; exact h)
      simp only [value,← Nat.pow_mod]
      rw [pow_succ q (s+1)]
      exact rung_good hn ha hq h₁ hh _

theorem rung_e (n x q j : ℕ) (v : Result) : (rung n x q j v).e = v.e*q := by
  unfold rung
  split <;> simp_all [rise]

theorem rung_counts (n x q j : ℕ) (v : Result) :
    (rung n x q j v).powers = j+v.powers ∧ (rung n x q j v).products = v.products := by
  unfold rung
  split <;> exact ⟨rfl,rfl⟩

theorem climb_cost (n x q s : ℕ) (k : Bool) :
    let r := climb n x q k s
    r.powers ≤ (s+1)*calls q ∧ r.products = 0 ∧ r.e ∣ q^(s+1) ∧
      (k = false → r.e ≤ 2^r.powers) := by
  induction s generalizing x with
  | zero =>
    simp only [climb,leaf,count,zero_add,pow_one,one_mul]
    split_ifs <;> simp_all [done,lose,calls_cover]
    exact Nat.one_le_pow _ _ (by decide)
  | succ s ih =>
    dsimp only
    rw [climb]
    split
    · simp [done]
    dsimp only
    obtain ⟨hh,hj,hd,ht⟩ := ih (compute n x q).1
    rw [rung_e, (rung_counts _ _ _ _ _).1, (rung_counts _ _ _ _ _).2, count,
      pow_succ q (s+1), Nat.add_mul (s+1), one_mul]
    refine ⟨by omega,hj,mul_dvd_mul hd (dvd_refl _),fun hk => ?_⟩
    rw [pow_add, mul_comm _ q]
    exact Nat.mul_le_mul (calls_cover _) (ht hk)

end BitRace.EF.Criterion.Shared

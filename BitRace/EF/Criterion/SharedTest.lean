import BitRace.EF.Criterion.Shared

/-! 分治版不要求根节点等于 n−1。若只知道 m ∣ n−1 的分解，
    可先将原底数投影到 m 次单位根后调用相同内核。 -/

namespace BitRace.EF.Criterion.Shared

open LargeOrder BitRace.Replay.Composite

variable {T : Block} {n a u : ℕ}

def checkWith (n a : ℕ) (get : Unit → Result) : Bool :=
  if 0 < a ∧ a < n then
    let v := get ()
    v.ok && decide (n < v.e^3 ∧ n.Coprime v.c ∧ hit v.e ((n-1)/v.e) = false)
  else false

def check (n a : ℕ) (T : Block) : Bool :=
  checkWith n a (fun _ => solve n a false T)

theorem at_root (hT : valid T) (ha : 0 < a) (ha' : a < n) :
    Good n a (mass T) (solve n a false T) := by
  simpa only [Nat.mod_eq_of_lt ha'] using solve_spec hT (by omega : 1 < n) ha
    (k := false) (by simp)

theorem checkWith_iff {m : ℕ} {get : Unit → Result} (hd : m ∣ n-1)
    (hg : 0 < a → a < n → Good n a m (get ())) :
    checkWith n a get = true ↔ Pass n a ∧ a^m ≡ 1 [MOD n] := by
  by_cases hb : 0 < a ∧ a < n
  · obtain ⟨ha,ha'⟩ := hb
    rw [checkWith,ite_eq_left ⟨ha,ha'⟩,Bool.and_eq_true,decide_eq_true_eq]
    let v := get ()
    obtain ⟨he,ho,ht⟩ := hg ha ha'
    have hv : v.e ∣ n-1 := he.trans hd
    have hf : 0 < v.e := Nat.pos_of_dvd_of_pos hv (by omega)
    have hu : n = v.e * ((n-1)/v.e) + 1 := by
      rw [Nat.mul_div_cancel' hv,Nat.sub_add_cancel (by omega)]
    constructor
    · rintro ⟨h,h₁,h₂,h₃⟩
      exact ⟨⟨_,_,hu,h₁,tracked ha ha' (ht h) h₂,
        fun h₄ => Bool.false_ne_true (h₃.symm.trans (hit_iff.mpr h₄))⟩,ho.mp h⟩
    · rintro ⟨h,h₁⟩
      have hp := sound h
      have h₂ := ho.mpr h₁
      have h₃ := ht h₂
      obtain ⟨F,u,_,hc,hc',_⟩ := h
      have hf' : 0 < F := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hc
      have heq := (order_at_prime hp (tracked ha ha' h₃ (h₃.paid hp)) hf).symm.trans
        (order_at_prime hp hc' hf')
      exact ⟨h₂,by rwa [heq],h₃.paid hp,Bool.eq_false_iff.mpr
        (fun h₄ => (hit_sound hf hu (hit_iff.mp h₄)).2 hp)⟩
  · have hp : ¬ Pass n a := by
      rintro ⟨_,_,_,_,he,_⟩
      exact hb ⟨he.1,he.2.1⟩
    simp [checkWith,hb,hp]

theorem check_iff_pass (hT : valid T) (hd : mass T ∣ n-1) :
    check n a T = true ↔ Pass n a ∧ a^(mass T) ≡ 1 [MOD n] :=
  checkWith_iff hd (at_root hT)

theorem fermat (h : Pass n a) : a^(n-1) ≡ 1 [MOD n] := by
  obtain ⟨F,u,hu,_,hc,_⟩ := h
  apply raise hc.2.2.1
  rw [hu,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

theorem equivalent (hT : valid T) (hd : mass T = n-1) :
    check n a T = LargeOrder.test n a := by
  apply Bool.eq_iff_iff.mpr
  rw [test_iff,check_iff_pass hT (dvd_of_eq hd),hd]
  exact ⟨And.left,fun h => ⟨h,fermat h⟩⟩

def partialTest (n a u : ℕ) (T : Block) :=
  check n (Binary.compute n a u).1 T

theorem partial_iff (hT : valid T) (hu : n = mass T * u + 1) :
    partialTest n a u T = true ↔ Pass n (a^u%n) := by
  have hd : mass T ∣ n-1 := by rw [hu,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  rw [partialTest,Binary.value,check_iff_pass hT hd]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have hp := sound h
  have ha : ¬ n ∣ a := by
    intro hd'
    have hpos : 0 < u := by
      have := hp.two_le
      by_contra! h₀
      rw [show u = 0 by omega,mul_zero] at hu
      omega
    have hzero := Nat.mod_eq_zero_of_dvd (hd'.trans (dvd_pow_self a hpos.ne'))
    rw [hzero] at h
    obtain ⟨_,_,_,_,he,_⟩ := h
    exact lt_irrefl _ he.1
  have h₁ := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr ha).symm
  rw [Nat.totient_prime hp,show n-1 = u * mass T by rw [hu,Nat.add_sub_cancel,mul_comm],
    pow_mul] at h₁
  exact ((Nat.mod_modEq _ _).pow _).trans h₁

end BitRace.EF.Criterion.Shared

import BitRace.Replay.Composite.Screen
import BitRace.Replay.Composite.Structure

namespace BitRace.Replay.Composite.Late

def N (a : ℕ) := 2^(3*a)+1

variable {a m : ℕ}

theorem size_N (ha : 0 < a) : (N a).size = 3*a+1 := by
  have ht : 1 < 2^(3*a) := one_lt_pow₀ (by decide) (by omega)
  have h : 3*a < (N a).size := Nat.lt_size.mpr (by unfold N; omega)
  have h' : (N a).size ≤ 3*a+1 := Nat.size_le.mpr (by unfold N; rw [pow_succ]; omega)
  omega

theorem odd_N (ha : 0 < a) : N a % 2 = 1 := by
  unfold N
  rw [show 3*a = (3*a-1)+1 by omega,pow_succ]
  omega

theorem composite (ha : 0 < a) : ¬ (N a).Prime := by
  let t := 2^a
  have ht : 1 < t := one_lt_pow₀ (by decide) ha.ne'
  have he : N a = t^3+1 := by unfold N t; rw [mul_comm 3, pow_mul]
  have hd : t+1 ∣ N a := by
    refine ⟨t^2+1-t,?_⟩
    rw [he,mul_comm, Nat.sub_mul]
    have h : (t^2+1)*(t+1) = t^3+1+t*(t+1) := by ring
    omega
  intro hp
  have hl := Nat.pow_lt_pow_right ht (by decide : 1 < 3)
  rw [pow_one] at hl
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

/-- 使指数被每个可能的奇素因子的 p−1 整除。 -/
theorem unblocked (ha : 0 < a) (hm : 0 < m) (hd : m.factorial ∣ a) :
    ¬ Screen.Block m (N a) := by
  rintro (h|⟨_,h⟩)
  · have : 0 < 2^(3*a) := by positivity
    unfold N at h
    omega
  apply h
  apply Nat.coprime_of_dvd
  intro p hp hn hv
  have h₂ : ¬ p ∣ 2 := by
    intro hh
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
    have := Nat.mod_eq_zero_of_dvd hn
    have := odd_N ha
    omega
  have hc := (hp.coprime_iff_not_dvd.mpr h₂).symm
  have hf : p.totient ∣ 3*a := by
    rw [Nat.totient_prime hp]
    have := hp.two_le
    exact (Nat.dvd_factorial (by omega) ((Nat.sub_le p 1).trans (Nat.le_of_dvd hm hv))).trans
      (hd.trans (dvd_mul_left _ _))
  obtain ⟨r,hr⟩ := hf
  have he : N a ≡ 2 [MOD p] := by
    unfold N
    rw [hr,pow_mul]
    simpa using ((Nat.ModEq.pow_totient hc).pow r).add_right 1
  exact h₂ ((he.dvd_iff (dvd_refl _)).mp hn)

/-- 底数 2 的每一次平方都不会得到 1。包括最终 2^Q，Q=2^(3a)。 -/
theorem no_one (ha : 0 < a) (i : ℕ) : ¬ 2^(2^i) ≡ 1 [MOD N a] := by
  intro h
  let t : ZMod (N a) := 2
  have hv : t^(2^i) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
    exact h
  have hs : t^(3*a) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (N a) (N a)).mpr (dvd_refl _)
    change ((↑(2^(3*a)+1 : ℕ) : ZMod (N a))) = 0 at this
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at this
    exact this
  have he : t^(3*(2*a)) = 1 := by
    rw [show 3*(2*a) = 3*a*2 by ring,pow_mul,eq_neg_of_add_eq_zero_left hs]
    ring
  have hd := orderOf_dvd_of_pow_eq_one hv
  have hc := ((show Nat.Coprime 2 3 by decide).pow_left i).of_dvd_left hd
  have ho := hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one he)
  have hb : 2^(2*a) ≡ 1 [MOD N a] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.mp ho
  have ht : 1 < 2^(2*a) := one_lt_pow₀ (by decide) (by omega)
  have hl : 2^(2*a) < N a := Nat.lt_succ_of_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ht.ne' (hb.eq_of_lt_of_lt hl (ht.trans hl))

theorem k_two {a : ℕ} (ha : 0 < a) (hb : 65 ≤ (N a).size) :
    let z := ((N a).size+7)/8
    8 < 2^z ∧ N a < (2^z)^8 ∧ (2^z)^4 ≤ 2^(3*a) := by
  dsimp
  rw [size_N ha] at hb ⊢
  rw [← pow_mul, ← pow_mul]
  refine ⟨?_, Nat.size_le.mp (by rw [size_N ha]; omega), Nat.pow_le_pow_right (by decide) (by omega)⟩
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 3 < _ by omega)

theorem family (m b : ℕ) (hm : 0 < m) :
    ∃ a, 0 < a ∧ b < (N a).size ∧ N a % 2 = 1 ∧ ¬ (N a).Prime ∧
      ¬ Screen.Block m (N a) ∧ (∀ j, ¬ Hit (2^(3*a)) 1 j) ∧
      ∀ i : ℕ, ¬ 2^(2^i) ≡ 1 [MOD N a] := by
  let a := m.factorial*(b+1)
  have h : b+1 ≤ a := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
  have ha : 0 < a := by omega
  exact ⟨a,ha,by rw [size_N ha]; omega,odd_N ha,composite ha,
    unblocked ha hm (dvd_mul_right _ _),by simp [Hit],no_one ha⟩

/-- 在这个家族上到达全宽写回链的实现，连预算内版 E3 也不成立。 -/
theorem full_width {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (hm : 0 < m) (start : ℕ)
    (path : ∀ a, 0 < a → start ≤ (N a).size → ¬ Screen.Block m (N a) →
      ∃ z ∈ (P.tree (N a)).leaves, ∃ v : List ℕ, Chain v ∧ 2^(3*a) ∈ v ∧
        (N a).size * (v.length-1) ≤ (P.tree (N a)).ticks z) :
    ¬ Nonprimes (P.machine e) := by
  rintro ⟨b,h⟩
  obtain ⟨a,ha,hl,_,hn,hw,_,_⟩ := family m (start+b+65) hm
  obtain ⟨z,hz,v,hv,hmv,hwrites⟩ := path a ha (by omega) hw
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmv
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  have hlow := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hv.exponent_le _ _ hi)
  have hb : 65 ≤ (N a).size := by omega
  have ht := ((P.tree (N a)).rejection_complete hb).mp
    (fun c hc _ => h _ (by omega) _ hn rfl c hc) z hz
  rw [Tree.time_ticks hz] at ht
  have hcap := (CM.V_lt_U hb).trans (CM.U_lt_mul_pred hb)
  have hlen : (N a).size - 1 ≤ v.length-1 := by rw [size_N ha]; omega
  have := (Nat.mul_le_mul_left (N a).size hlen).trans hwrites
  omega

end BitRace.Replay.Composite.Late

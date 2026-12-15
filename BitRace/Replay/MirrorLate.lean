import BitRace.Replay.MirrorReplay
import BitRace.EF.Criterion.RowCost
import BitRace.Handoff

/-! 双向加速后，仍有任意大的素数必须走余下的分支。
    这里只排除把未绕回的中间行逐系数物化的实现。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion.Single EF.Criterion.Single.Storage Finset

variable {n p r C T : ℕ}

theorem short_side (h8 : n%8 = 3) : span n.bits = 2 := by
  let z := n/8
  have hn : n = Nat.bit true (Nat.bit true (Nat.bit false z)) := by
    simp [Nat.bit_val,z];omega
  by_cases hz : z = 0
  · have eq : n = 3 := by unfold z at hz;omega
    rw [eq]
    rfl
  rw [hn,Nat.bits_append_bit _ true (by simp),Nat.bits_append_bit _ true (by simp),
    Nat.bits_append_bit _ false (by omega)]
  rfl

theorem fallback (hp : p.Prime) (h8 : p%8 = 3) (hb : 65 ≤ p.size) :
    verdict p = none ∧ long p.bits = false ∧
    both p = EF.Criterion.Single.finish p (Select.radix p.size 2) ∧
    limit p.size < Select.radix p.size 2 ∧ Select.radix p.size 2 < p := by
  have large : 8 ≤ p := Nat.lt_size.mp (by omega : 3 < p.size)
  have screen : verdict p = none := by
    unfold verdict early
    rw [ite_eq_right (by omega),ite_eq_right]
    intro bad
    have h₃ : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h;omega
    have h₅ : ¬ 5 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h;omega
    omega
  have gate : long p.bits = false := by
    rw [long,Nat.size_eq_bits_len,short_side h8]
    exact decide_eq_false (by omega)
  have lt := (Select.sufficient hp.two_le hb (by decide : 1 ≤ 2) (by omega)
    (Nat.odd_iff.mpr (by omega)) (Select.shape_mod (.inl h8))).1
  refine ⟨screen,gate,?_,?_,lt⟩
  · rw [both,select,ite_eq_right (by omega),ite_eq_right (by omega),gate,
      ite_eq_right (by decide),Select.hybrid,ite_eq_left ⟨hb,.inl h8⟩]
  · exact (Select.room hb).2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- 允许共享加法链、每行单独缩放和逐项取任意带符号代表元。
    只对实际存在逐项写入费用的实现使用。 -/
def Explicit (p r T : ℕ) [Fact p.Prime] : Prop :=
  ∃ G : ℕ → Prop, G p ∧
    (∀ e, G e → 2 ≤ e → ∃ i j, G i ∧ G j ∧ 0 < i ∧ 0 < j ∧ i+j=e) ∧
    ∀ t, G t → t < r → r ≤ 2*t → ∃ c : ZMod p, c ≠ 0 ∧ ∃ code : ℕ → ℕ,
      (∀ i < t/4, (code i : ZMod p) = entry 1 c t i ∨ (code i : ZMod p) = -entry 1 c t i) ∧
      ∑ i ∈ range (t/4), (code i).size ≤ T

theorem explicit_slow [Fact p.Prime] (hb : 2048 ≤ p.size) (slack : C ≤ p.size)
    (hr : limit p.size < r) (lt : r < p) (paid : Explicit p r T) : CM.V p.size + C < T := by
  obtain ⟨G,fin,steps,h⟩ := paid
  have big : 2 ≤ r := by
    have := Nat.pow_le_pow_left (by omega : 10 ≤ p.size+10) 2
    unfold limit at hr
    omega
  obtain ⟨t,ht,small,bound⟩ := crosses steps big lt.le fin
  obtain ⟨c,nz,f,hf,cost⟩ := h t ht small bound
  exact any_signed nz (small.trans lt) hb hr (by omega) slack f hf cost

theorem late_prime (L : ℕ) : ∃ p : ℕ, p.Prime ∧ p%8=3 ∧ L ≤ p.size := by
  obtain ⟨p,hp,pr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (2^L)
    (by decide : (8:ℕ) ≠ 0) (by decide : Nat.Coprime 3 8)
  exact ⟨p,pr,hm,(Nat.lt_size.mpr hp.le).le⟩

theorem Backend.no_E2 {S : Type} {B : Backend S} {M : Machines} {K L : ℕ}
    (replay : Handoff.Replays M (B.tree K))
    (paid : ∀ p : ℕ, ∀ [Fact p.Prime], L ≤ p.size → p%8 = 3 → verdict p = none →
      long p.bits = false → Explicit p (Select.radix p.size 2) (B.W p)) :
    ¬ Handoff.E2 M C := by
  rintro ⟨i,good⟩
  obtain ⟨p,hp,h8,hb⟩ := late_prime (i+L+C+2048)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨none',gate,_,hr,lt⟩ := fallback hp h8 (by omega)
  have slow := explicit_slow (C := C) (by omega) (by omega) hr lt
    (paid p (by omega) h8 none' gate)
  obtain ⟨_,bad,_⟩ := B.extra (K := K) hp false true
  have le := good p hp (by omega) [false,true] (by simp [budget];omega)
    ((replay _ _).1.trans bad)
  rw [(replay _ _).2,B.charge,work,ite_eq_left none'] at le
  omega

end BitRace.Replay.Mirror

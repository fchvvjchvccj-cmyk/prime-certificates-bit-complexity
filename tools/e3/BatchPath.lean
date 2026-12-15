import BitRace.EF.Criterion.Cluster
import BitRace.Replay.Composite.PrefixTrace
import BitRace.Replay.Composite.OddWord

/-! 对接 E0a 的 R0087。只用返回指数消去底数，不要求它在合数上最小。 -/
namespace BitRace.Replay.Composite.Spaced

open BitRace.EF.Criterion BitRace.EF.Criterion.Shared BitRace.EF.Criterion.Shared.Cluster
open ShortWord

variable {n a p d : ℕ} {T : Batch}

theorem batch (ha : 1 < a) (hb : a < n) (hn : ¬ n.Prime)
    (h₁ : a^(n-1)%n = 1) (h₂ : p ≤ orderOf (a : ZMod n))
    (hT : certified T) (he : valueOf T = n-1) :
    let v := descend n a false T
    v.ok = true ∧ p ≤ v.e ∧ p ≤ 2^v.powers ∧ checkBatch n a T = false := by
  have hi := ha.trans hb
  have hg := descend_good hT hi (by omega : 0 < a) (k := false) (by simp)
  rw [Nat.mod_eq_of_lt hb,he] at hg
  have ho := hg.2.1.mpr (by rw [Nat.ModEq,Nat.mod_eq_of_lt hi,h₁])
  have hd := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr (hg.2.2 ho).unit)
  have hv := Nat.pos_of_dvd_of_pos hg.1 (by omega)
  have hl := h₂.trans (Nat.le_of_dvd hv hd)
  refine ⟨ho,hl,hl.trans ((descend_cost hT n a false).cover rfl),?_⟩
  rw [(checkBatch_spec hT he a).1,Bool.eq_false_iff]
  exact fun h => hn (LargeOrder.sound (LargeOrder.test_iff.mp h))

theorem scan_cost {J C c N : ℕ} (hb : 65 ≤ n.size) (hc : C ≤ n.size)
    (hl : 2^J < p) (hpow : p ≤ 2^c) (hN : n.size ≤ J*N) :
    CM.V n.size+C < c*(16*J*N^2) := by
  have hf := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_le hpow)
  have hbill : 16*n.size^2 ≤ c*(16*J*N^2) := by
    calc
      _ ≤ 16*(J*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
      _ = J*(16*J*N^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hf.le
  have hv' := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  have hsq : n.size ≤ n.size^2 := Nat.le_self_pow (by decide) _
  omega

theorem batch_limit (m b J C : ℕ) [NeZero m] (hd : 7 ≤ d) :
    ∃ n i : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.hit n = false ∧ (∀ K, Dyadic.work K n = negative K n.size) ∧
      d ≤ width n.size ∧ i < 2^width n.size ∧
      ¬ Monotone.banned (Prefix.high d (width n.size) i) ∧
      (1+i)^(n-1)%n = 1 ∧ ∀ T, certified T → valueOf T = n-1 →
        let v := descend n (1+i) false T
        v.ok = true ∧ n.size ≤ 24*v.e ∧ checkBatch n (1+i) T = false ∧
        n.size ≤ 24*2^v.powers ∧
        ∀ N : ℕ, n.size ≤ J*N →
          CM.V n.size+C < v.powers*(16*J*N^2) := by
  obtain ⟨p,n,i,hl,hi,he,ho,hn,hb,_,hh,hk,hw,hz,hg,ha,hx,hy,hr,hu⟩ :=
    through m (b+C+2^J+65) hd
  have hpos : 0 < 2^J := by positivity
  have hs : n.size ≤ 24*p := by
    apply Nat.size_le.mpr
    rw [he,six]
    have hh' := geom (by decide : 1 < 6^8) p
    have hv : (6^8)^p ≤ 2^(24*p) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    omega
  refine ⟨n,i,by omega,ho,hn,hb,hh,hk,hw,hz,hg,hy,fun T hv hm => ?_⟩
  obtain ⟨hok,he',hpow,hno⟩ := batch ha hx hn hy hr hv hm
  have hlow := hs.trans (Nat.mul_le_mul_left 24 he')
  refine ⟨hok,hlow,hno,hs.trans (Nat.mul_le_mul_left 24 hpow),fun N hN => ?_⟩
  exact scan_cost (by omega) (by omega) (by omega : 2^J < p) hpow hN

theorem bookend_limit (m b J C : ℕ) [NeZero m] :
    ∃ n i : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.hit n = false ∧ (∀ K, Dyadic.work K n = negative K n.size) ∧
      i < 2^width n.size ∧
      let a := Bookend.base (width n.size) i
      a^(n-1)%n = 1 ∧ orderOf (a : ZMod n)^3 ≤ n ∧
        ∀ T, certified T → valueOf T = n-1 →
          let v := descend n a false T
          v.ok = true ∧ n.size ≤ 16*v.e ∧ checkBatch n a T = false ∧
          n.size ≤ 16*2^v.powers ∧
          ∀ N : ℕ, n.size ≤ J*N →
            CM.V n.size+C < v.powers*(16*J*N^2) := by
  obtain ⟨p,n,i,hl,hi,hs,ho,hn,hb,_,hh,hk,hz,ha,hx,hy,hr,hu⟩ :=
    bookend_family m (b+C+2^J+65)
  have hpos : 0 < 2^J := by positivity
  refine ⟨n,i,by omega,ho,hn,hb,hh,hk,hz,hy,hu,fun T hv hm => ?_⟩
  obtain ⟨hok,he',hpow,hno⟩ := batch ha hx hn hy hr hv hm
  exact ⟨hok,hs.trans (Nat.mul_le_mul_left 16 he'),hno,hs.trans (Nat.mul_le_mul_left 16 hpow),
    fun _ hN => scan_cost (by omega) (by omega) (by omega : 2^J < p) hpow hN⟩

#print axioms bookend_limit
#print axioms scan_cost
#print axioms batch
#print axioms batch_limit

end BitRace.Replay.Composite.Spaced

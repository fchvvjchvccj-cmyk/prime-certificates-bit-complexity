import tools.e3.PowerPeriod

/-! 固定观察器的真实样例和五列费用边界。仅在给定段费用下推出超支。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {K M m : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Ternary.Front (Coin.Place K M Q S))}

open BitRace.Marked.MontGuard

theorem clean_small (pos : 0 < b)
    (low : ∀ x, 0 < x → x ≤ 102 → x.Coprime b)
    {m : ℕ} (bound : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 102) :
    (ones b).Coprime m := by
  apply Nat.coprime_of_dvd
  intro p hp pn pm
  have cp := Power.transfer pos low hp.pos (bound p hp pm)
  exact hp.coprime_iff_not_dvd.mp cp pn

theorem wheel_bound (p : ℕ) (pr : p.Prime) (dv : p ∣ 111546435) : p ≤ 102 := by
  rw [show 111546435=3*5*7*11*13*17*19*23 by decide] at dv
  simp only [pr.dvd_mul] at dv
  rcases dv with ((((((a|a)|a)|a)|a)|a)|a)|a <;>
    exact (Nat.le_of_dvd (by decide) a).trans (by decide)

theorem sample : Hard 131072 111546435 220729 := by
  have pos : 0 < (220729:ℕ) := by decide
  have low (x : ℕ) (hx : 0 < x) (le : x ≤ 102) : x.Coprime 220729 := by
    have small (p : ℕ) (pr : p.Prime) (dv : p ∣ 220729) : 102 < p := by
      rw [show 220729=103*2143 by decide,pr.dvd_mul] at dv
      rcases dv with l|r
      · rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp l];decide
      · rw [(Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 2143)).mp r];decide
    apply Nat.coprime_of_dvd
    intro p pr dv pn
    exact (small p pr pn).not_ge ((Nat.le_of_dvd hx dv).trans le)
  have h := residue_ok 2 220729 15 27591 (by decide)
  rw [show residue 2 220729 15 27591 = 1 by decide +kernel] at h
  have fermat : 2^(220729-1) ≡ 1 [MOD 220729] := by
    rw [show 220729-1=27591*8 by decide,pow_mul]
    simpa only [one_pow] using h.symm.pow 8
  refine ⟨by decide,by rw [size_ones];decide,by decide,?_,fermat,
    ⟨27591,3,by decide,by decide,h.symm⟩,clean_small pos low wheel_bound,
    fun x hx le => Power.transfer pos low hx (by omega)⟩
  intro pr
  have := (Nat.dvd_prime pr).mp (by decide : 103 ∣ 220729)
  omega

def fiveCost (K N L : ℕ) :=
  10*(3*K+2) + ((L*N+1)/2)*((12*K+8)*(N-5)+4) + L

theorem example_clock :
    limbs 220729 16384 = 14 ∧ Coin.allowance 16384 220729 0 = 359558201 ∧
    CM.V 220729 = 32481640901 ∧ fiveCost 16384 14 3188 = 39489727896 ∧
    Coin.allowance 16384 220729 0 + 3211380 + 3188 + fiveCost 16384 14 3188 =
      CM.V 220729 + 7370859764 := by
  have v : CM.V 220729 = 32481640901 := by
    iterate 12 rw [CM.V_step (by decide)]
    rw [CM.V_small (by decide)]
    decide +kernel
  rw [v]
  decide +kernel

theorem forever (K j : ℕ) (c : Bool) :
    let n := ones 220729
    let v := decode n ((2^K)^limbs n.size K) (Marked.base [c])
    ¬ v^(2^j) ≡ 1 [MOD n] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD n] := by
  let n := ones 220729
  have odd := odd_ones (by decide : 0 < 220729)
  have unit := ((Nat.coprime_two_left.mpr odd).pow_left K).pow_left (limbs n.size K)
  have h := represented (x:=Marked.base [c]) odd.pos unit
  rw [← pow_mul] at h
  intro n' v
  have eq := persists (by decide : 103 ∣ 220729) c h j
  rw [pow_mul] at eq
  exact eq

end BitRace.Replay.Composite.ShapeTest.Power

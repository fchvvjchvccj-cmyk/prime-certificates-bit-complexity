import BitRace.Replay.SharedGoal

/-! A single graph shares all the global and local projections. -/
namespace BitRace.ShortSeeds.Shared
open BitRace.Relations Finset

variable {n F : ℕ} {l : ℕ → ℕ} {x : Labels n F l}

def check (n F : ℕ) (l : ℕ → ℕ) (x : Labels n F l) :=
  (decide (2 ≤ n ∧ n ≤ F^4 ∧ F ∣ n-1 ∧ read x (n-1) = 1 ∧
    n.Coprime (read x 3*(∏ p ∈ F.primeFactors, (read x ((n-1)/p)-1)))) &&
    decide (∀ j, x (graph n F l j).a*x (graph n F l j).b ≡ x (graph n F l j).c [MOD n])) &&
  decide ((seeds n).filter (fun t => 0 < l t ∧ l t < n ∧ read x (l t) = t) = seeds n)

theorem checked (hb : 131072 ≤ n.size) (yes : check n F l x = true) : n.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,filter_eq_self] at yes
  obtain ⟨⟨⟨hn,size,fac,last,cop⟩,rows⟩,hits⟩ := yes
  have short : Short n l := fun i hi => ⟨(hits i hi).1,(hits i hi).2.1⟩
  obtain ⟨unit,all⟩ := Nat.coprime_mul_iff_right.mp cop
  have lit (t) (m : t ∈ pool n.size (goals n F l)) (p : 0 < t) :=
    decode (x := x) short rows unit m p
  have law : (read x 1 : ZMod n)^(n-1) = 1 := by
    rw [lit _ (terminal n F l) (by omega),last,Nat.cast_one]
  have seed : Fourth.Generates (read x 1 : ZMod n) (EF.Criterion.Smooth.cutoff n.size) := by
    intro t ht
    exact ⟨l t,by rw [lit _ (prime_slot F l ht) (hits t ht).1,(hits t ht).2.2]⟩
  apply Fourth.criterion hn (EF.Criterion.power_one_iff.mp law)
    (Fourth.Scale.high hn hb law seed) _ size
  intro q pr dv
  let : Fact q.Prime := ⟨pr⟩
  let g := (read x 1 : ZMod q)
  let φ := ZMod.castHom dv (ZMod q)
  have eq : g^(n-1) = 1 := by simpa only [map_pow,map_natCast,map_one,g] using congrArg φ law
  have pos : 0 < n-1 := by omega
  have nz : g ≠ 0 := fun e => by rw [e,zero_pow pos.ne'] at eq;exact zero_ne_one eq
  apply dvd_trans _ (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  apply Column.full_factor pos (orderOf_dvd_iff_pow_eq_one.mpr eq) fac
  intro p hp sub
  have clean := (Nat.coprime_prod_right_iff.mp all) p hp
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have high := Nat.div_pos (Nat.le_of_dvd pos (div.trans fac)) prime.pos
  have e : g^((n-1)/p) = read x ((n-1)/p) := by
    simpa only [map_pow,map_natCast,g] using congrArg φ (lit _ (projected n l hp) high)
  rw [orderOf_dvd_iff_pow_eq_one.mp sub] at e
  have ge : 1 ≤ read x ((n-1)/p) := by
    by_contra! no
    rw [show read x ((n-1)/p) = 0 by omega,Nat.cast_zero] at e
    exact one_ne_zero e
  apply pr.coprime_iff_not_dvd.mp (clean.of_dvd_left dv)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ge,Nat.cast_one,← e,sub_self]

end BitRace.ShortSeeds.Shared

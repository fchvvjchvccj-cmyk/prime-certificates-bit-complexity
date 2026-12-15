import BitRace.Replay.StretchVector

/-! An entire batch of divsteps. The recurrence is driven only by
the approximate high input and the low residues. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

def plan (lo hi : Duo) : ℕ → Map2
  | 0 => unit2
  | i+1 =>
    let m := plan lo hi i
    update (choose (divide (2^i) (app m lo)) (app m hi)) m

theorem plan_bound (lo hi : Duo) (i : ℕ) : bounded (plan lo hi i) (2^i) := by
  induction i with
  | zero => norm_num [plan,bounded,unit2,weight]
  | succ i ih => rw [plan,pow_succ'];exact update_bound ih (pick_small _ _)

structure Stage (a lo hi b : Duo) (i : ℕ) : Prop where
  value : app (plan lo hi i) a=scaled (2^i) b
  gcd : content b=content a
  pivot : odd b
  top : height b ≤ height a
  bot : height a ≤ 3^i*height b
  shrink : 3^i*area b ≤ 2^i*area a

theorem initial (a lo hi : Duo) (ho : odd a) : Stage a lo hi a 0 := by
  refine ⟨?_,rfl,ho,le_rfl,by simp,by simp⟩
  simp [plan,app,unit2,dot,scaled]

theorem advance {a lo hi b : Duo} {i : ℕ} {u e : ℤ}
    (hc : 0<u) (he : 0≤e)
    (low : reveals (2*(2^i)) a lo)
    (approx : gap a (scaled u hi) e) (tiny : 16*e*3^i ≤ height a)
    (h : Stage a lo hi b i) : ∃ d, Stage a lo hi d (i+1) := by
  let m := plan lo hi i
  let l := divide (2^i) (app m lo)
  let k := app m hi
  let p := choose l k
  have hv : app m a=scaled (2^i) b := h.value
  have hm : (0:ℤ)<2^i := by positivity
  have h3 : (0:ℤ)<3^i := by positivity
  have hx : l.x%2=b.x%2 := parity m.top hm low (congrArg Duo.x hv)
  have hy : l.y%2=b.y%2 := parity m.bot hm low (congrArg Duo.y hv)
  have hh := hi_update he (plan_bound lo hi i) approx
  rw [h.value] at hh
  have size : 16*e ≤ height b := by
    apply le_of_mul_le_mul_right _ h3
    exact (tiny.trans h.bot).trans_eq (mul_comm _ _)
  have bound : 16*(2^i*e) ≤ 2^i*height b := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left size hm.le
  have drop : Reduced b (act p b) := pick_run hm hc hx hy h.pivot hh bound
  refine ⟨act p b,?_,drop.same.trans h.gcd,drop.next,drop.top.trans h.top,?_,?_⟩
  · change app (update p m) a=scaled (2^(i+1)) (act p b)
    rw [pow_succ']
    exact update_eq hv (pick_exact hx hy)
  · rw [pow_succ,mul_assoc]
    exact h.bot.trans (mul_le_mul_of_nonneg_left drop.bot h3.le)
  · rw [pow_succ,mul_assoc,pow_succ,mul_assoc]
    calc
      _ ≤ 3^i*(2*area b) := mul_le_mul_of_nonneg_left drop.shrink h3.le
      _ = 2*(3^i*area b) := mul_left_comm _ _ _
      _ ≤ 2*(2^i*area a) := mul_le_mul_of_nonneg_left h.shrink (by decide)
      _ = _ := mul_left_comm _ _ _

theorem stages {a lo hi : Duo} {K i : ℕ} {u e : ℤ}
    (hc : 0<u) (he : 0≤e) (odd0 : odd a)
    (low : reveals (2^K) a lo)
    (approx : gap a (scaled u hi) e) (tiny : 16*e*3^K ≤ height a)
    (h : i≤K) : ∃ d, Stage a lo hi d i := by
  induction i with
  | zero => exact ⟨a,initial a lo hi odd0⟩
  | succ i ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    have dvd : (2:ℤ)*2^i ∣ 2^K := by rw [← pow_succ'];exact pow_dvd_pow _ h
    have tiny' : 16*e*3^i ≤ height a :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by decide : (1:ℤ)≤3) (show i≤K by omega))
        (show 0≤16*e by positivity)).trans tiny
    exact advance hc he ⟨dvd.trans low.1,dvd.trans low.2⟩ approx tiny' hb

end BitRace.PowerClass.Stretch.Sparse.Descend

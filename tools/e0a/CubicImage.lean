import CubicGap

/-! 单个循环像中的精确失败数，及多个降阶条件在同一个阶上的含义。 -/
namespace BitRace.CubicGate.Actual.Parts

theorem manyCuts {m d : ℕ} (mp : 0 < m) (dm : d ∣ m) (G : Finset ℕ)
    (good : ∀ g ∈ G, g ∣ m) :
    (∀ g ∈ G, ¬ d ∣ g) ↔ ∀ g ∈ G, ∃ r : ℕ, r.Prime ∧ r ∣ m/g ∧
      r^(g.factorization r+1) ∣ d := by
  constructor
  · intro h g hg
    exact obstruction dm (good g hg) mp (h g hg)
  intro h g hg dg
  obtain ⟨r,pr,dv,w⟩ := h g hg
  exact (attainable (good g hg) mp pr dv).2 (dvd_trans w dg)

theorem shortCut {K : Type*} [Field K] {a : K} {m i j g : ℕ} (mp : 0 < m)
    (top : a^m=1) (le : j ≤ i) (cut : Nat.gcd m (i-j)=g) :
    a^i=a^j ↔ orderOf a ∣ g := by
  rw [← cut,prune (orderOf_dvd_of_pow_eq_one top)]
  constructor
  · intro e
    exact (Nat.modEq_iff_dvd' le).mp (eqExp top mp e.symm)
  intro dv
  have one := orderOf_dvd_iff_pow_eq_one.mp dv
  calc
    a^i = a^(i-j)*a^j := by rw [← pow_add,Nat.sub_add_cancel le]
    _ = a^j := by rw [one,one_mul]

theorem badCount {K : Type*} [Field K] [DecidableEq K] {a : K} {m g : ℕ} (mp : 0 < m)
    (ord : orderOf a=m) (gm : g ∣ m) :
    ((Finset.range m).filter (fun i => (a^i)^g=1)).card=g := by
  classical
  obtain ⟨s,e⟩ := gm
  have gp : 0 < g := Nat.pos_of_mul_pos_right (e ▸ mp : 0 < g*s)
  have sp : 0 < s := Nat.pos_of_mul_pos_left (e ▸ mp : 0 < g*s)
  have sets : (Finset.range m).filter (fun i => (a^i)^g=1) =
      (Finset.range g).image (fun i => i*s) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,← pow_mul,← orderOf_dvd_iff_pow_eq_one,
      ord,e,Finset.mem_image,mul_comm g s,mul_dvd_mul_iff_right gp.ne']
    constructor
    · rintro ⟨hi,⟨k,rfl⟩⟩
      exact ⟨k,Finset.mem_range.mpr (lt_of_mul_lt_mul_left hi sp.le),mul_comm _ _⟩
    rintro ⟨k,hk,rfl⟩
    rw [mul_comm k s]
    exact ⟨Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) sp,dvd_mul_right _ _⟩
  rw [sets,Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right sp h),
    Finset.card_range]

end BitRace.CubicGate.Actual.Parts

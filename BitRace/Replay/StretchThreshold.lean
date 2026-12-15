import BitRace.Replay.StretchPascal

/-! Even the first one-way transfer of the full three-track panel
forces an unaffordable successful path. All alignment work and every
other payment on that path can be dropped from this lower bound. -/
namespace BitRace.PowerClass.Stretch.Dense

variable {b K N h m d t H v : ℕ}

inductive Mesh (leaf : ℕ → Prop) : ℕ → Prop where
  | single {h : ℕ} (pos : 0<h) (used : leaf h) : Mesh leaf h
  | join {h m : ℕ} (l : Mesh leaf h) (r : Mesh leaf m) : Mesh leaf (Nat.lcm h m)

variable {leaf : ℕ → Prop}

theorem Mesh.dvd (mesh : Mesh leaf H) {L : ℕ}
    (known : ∀ h : ℕ, 0<h → leaf h → h ∣ L) : 0<H ∧ H∣L := by
  induction mesh with
  | single pos used => exact ⟨pos,known _ pos used⟩
  | join _ _ a c => exact ⟨Nat.lcm_pos a.1 c.1,Nat.lcm_dvd a.2 c.2⟩

theorem Mesh.wide (mesh : Mesh leaf H) (big : 9 ≤ b) (terminal : b ≤ 4*H.size) :
    ∃ h : ℕ, leaf h ∧ b ≤ 8*h := by
  by_contra! missing
  obtain ⟨L,pos,bound,cover⟩ := dyadic ((b-1)/8) (by omega)
  have div : H ∣ L := (mesh.dvd (L:=L) (fun j hj hit =>
    cover j hj (by have := missing j hit;omega))).2
  have lim := Nat.size_le.mpr ((Nat.le_of_dvd pos div).trans_lt bound)
  omega

def firstPass (K h N : ℕ) := 2*(h*(3*K+1))*N

theorem one_way (wide : b ≤ 8*h) (fit : b ≤ K*N) :
    3*b^2 ≤ 4*firstPass K h N := by
  calc
    _ ≤ 3*(8*h*(K*N)) := by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul wide fit)
    _ = 4*(2*(h*(3*K))*N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (by omega))))

def Route (K b d t : ℕ) := ∃ H, b ≤ 4*Nat.size H ∧
  Mesh (fun h => h≤d ∨ ∃ N, b≤K*N ∧ firstPass K h N ≤ t) H

theorem one_way_floor (r : Route K b d t) (big : 9≤b) (low : 8*d<b) :
    3*b^2 ≤ 4*t := by
  obtain ⟨_,endOK,mesh⟩ := r
  obtain ⟨h,paid,wide⟩ := mesh.wide big endOK
  rcases paid with small|⟨N,fit,charge⟩
  · omega
  · exact (one_way wide fit).trans (Nat.mul_le_mul_left _ charge)

theorem over_cm (r : Route K b d t) (big : 97≤b) (low : 8*d<b)
    (race : 3*v ≤ 2*b^2+24*b) : v<t := by
  have floor := one_way_floor r (by omega) low
  have grow := Nat.mul_le_mul_right b big
  rw [← pow_two] at grow
  omega

theorem no_weighted_transfer (big : 97≤b) (low : 8*d<b) (race : 3*v ≤ 2*b^2+24*b)
    (T : Replay.Tree) (cost : Bits → ℕ)
    (hard : ∀ z ∈ T.leaves, T.accept z = true → Route K b d (cost z)) :
    ¬ T.leaves.sum (fun z => weight z * (cost z : ℚ)) <
        (v:ℚ) * (T.leaves.filter fun z => T.accept z = true).sum weight := by
  apply not_lt_of_ge
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have good : 0 ≤ weight z := by unfold weight;positivity
  split
  · rename_i hit
    have bound := over_cm (hard z hz hit) big low race
    rw [mul_comm (v:ℚ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound.le) good
  · rw [mul_zero]
    exact mul_nonneg good (Nat.cast_nonneg _)

end BitRace.PowerClass.Stretch.Dense


/-! Fusing the panels into one pass still needs a lot of aggregate
space. Here a leaf of index h pays h slots once; all h up to b/16
are free. A slot is an abstract accounting unit, not a claim that
every possible arithmetic algorithm uses a dense representation. -/
namespace BitRace.PowerClass.Stretch.Dense
variable {b H s t v : ℕ}

theorem staircase (j : ℕ) (big : 13 ≤ j) : 512*(j+1) ≤ 2^j := by
  induction j,big using Nat.le_induction with
  | base => decide +kernel
  | succ j _ ih => rw [pow_succ];omega

theorem width_gain {h : ℕ} (large : 8192 ≤ h) : 512*h.size ≤ h := by
  have hi : 13<h.size := Nat.lt_size.mpr large
  have lo : 2^(h.size-1) ≤ h := Nat.lt_size.mp (by omega)
  have step := staircase (h.size-1) (by omega)
  omega

inductive Bundle (b : ℕ) : ℕ → ℕ → Prop where
  | cheap {h s : ℕ} (pos : 0<h) (tiny : 16*h≤b) : Bundle b h s
  | block {h s : ℕ} (big : b<16*h) (bill : h≤s) : Bundle b h s
  | join {h m s q t : ℕ} (l : Bundle b h s) (r : Bundle b m q) (bill : s+q≤t) :
      Bundle b (Nat.lcm h m) t

theorem Bundle.factor (trace : Bundle b H s) {L rate : ℕ}
    (gain : ∀ h : ℕ, b < 16*h → rate*h.size ≤ h)
    (cover : Covers L (b/16)) :
    ∃ p x : ℕ, 0 < x ∧ x ≤ 2^p ∧ H ∣ L*x ∧ rate*p ≤ s := by
  induction trace with
  | @cheap h s pos tiny =>
    exact ⟨0,1,by decide,le_rfl,by simpa using cover h pos (by omega),by omega⟩
  | @block h s big bill =>
    exact ⟨h.size,h,by omega,(Nat.lt_size_self h).le,dvd_mul_left _ _,
      (gain h big).trans bill⟩
  | join _ _ bill left right =>
    obtain ⟨a,x,xp,xb,hx,u⟩ := left
    obtain ⟨c,y,yp,yb,hy,w⟩ := right
    refine ⟨a+c,x*y,Nat.mul_pos xp yp,?_,Nat.lcm_dvd ?_ ?_,by rw [mul_add];omega⟩
    · rw [pow_add]
      exact Nat.mul_le_mul xb yb
    · rw [← mul_assoc]
      exact hx.trans (dvd_mul_right _ _)
    · rw [mul_comm x y,← mul_assoc]
      exact hy.trans (dvd_mul_right _ _)

theorem Bundle.discount (trace : Bundle b H s) (big : 16 ≤ b)
    {rate : ℕ} (gain : ∀ h : ℕ, b < 16*h → rate*h.size ≤ h)
    (terminal : b ≤ 4*H.size) : rate*b ≤ 8*s := by
  obtain ⟨L,pos,bound,cover⟩ := dyadic (b/16) (by omega)
  obtain ⟨p,x,hx,lim,div,pay⟩ := trace.factor gain cover
  have cut : H < 2^(2*(b/16)+p) := by
    rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos pos hx) div).trans_lt
      ((Nat.mul_lt_mul_of_pos_right bound hx).trans_le (Nat.mul_le_mul_left _ lim))
  have width := Nat.size_le.mpr cut
  have bound' := Nat.mul_le_mul_left rate (by omega : b ≤ 8*p)
  rw [← mul_assoc,mul_comm rate 8,mul_assoc] at bound'
  omega

theorem Bundle.lower (trace : Bundle b H s) (large : 131072 ≤ b)
    (terminal : b ≤ 4*H.size) : 64*b ≤ s := by
  have raw := trace.discount (by omega) (rate:=512)
    (fun h cost => width_gain (by omega : 8192 ≤ h)) terminal
  omega

theorem medium_gain {h : ℕ} (large : 2048 ≤ h) : 128*h.size ≤ h := by
  by_cases high : 8192 ≤ h
  · have := width_gain high
    omega
  · have cap : h.size ≤ 13 := Nat.size_le.mpr (by omega)
    omega

theorem Bundle.medium (trace : Bundle b H s) (large : 32768 ≤ b)
    (terminal : b ≤ 4*H.size) : 16*b ≤ s := by
  have raw := trace.discount (by omega) (rate:=128)
    (fun h cost => medium_gain (by omega : 2048 ≤ h)) terminal
  omega

end BitRace.PowerClass.Stretch.Dense

namespace BitRace.PowerClass.Stretch.Dense
variable {K b H s t v : ℕ}

/-- A fused set of dense checks in which one time unit covers
at most 64 units of the logical payload. No multiplication, control,
certification, alignment or failed-attempt costs are included. -/
def Packed (b t : ℕ) : Prop :=
  ∃ H s : ℕ, b ≤ 4*H.size ∧ Bundle b H s ∧ s*b ≤ 64*t

theorem square_floor (r : Packed b t) (big : 131072 ≤ b) : b^2 ≤ t := by
  obtain ⟨H,s,term,trace,charge⟩ := r
  have min := Nat.mul_le_mul_right b (trace.lower big term)
  rw [mul_assoc,← pow_two] at min
  omega

theorem strict_cap (r : Packed b t) (big : 131072 ≤ b)
    (race : 3*v ≤ 2*b^2+24*b) : v<t := by
  have min := square_floor r big
  have high := Nat.mul_le_mul_right b big
  rw [← pow_two] at high
  omega

theorem many_slots (trace : Bundle b H s) (big : 131072 ≤ b) (term : b ≤ 4*H.size)
    {N : ℕ} (fit : b ≤ K*N) : 64*b^2 ≤ K*(s*N) := by
  calc
    _ = 64*b*b := by ring
    _ ≤ s*(K*N) := Nat.mul_le_mul (trace.lower big term) fit
    _ = _ := by ring

end BitRace.PowerClass.Stretch.Dense

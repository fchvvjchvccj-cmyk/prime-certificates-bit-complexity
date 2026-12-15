import RaceTurnLink

/-! 任意两个前缀的换元界。阶段可以稀疏选取，只要求最后还剩至少三位。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Finset

variable {p i j : ℕ} [Fact p.Prime]

def front (p i : ℕ) := (p-1)/2^(p.size-1-i)

theorem tail (h8 : p%8=5) (hij : i<j) (hj : j+4≤p.size) :
    Sparse p (front p i) (front p j) i := by
  let a := p.size-1-i
  let b := p.size-1-j
  let f := j-i
  have hb : 3≤b := by unfold b;omega
  have hf : 1≤f := by unfold f;omega
  have ha : a=f+b := by unfold a b f;omega
  let r := (p-1)%2^a
  let s := 2^f*((p-1)%2^b)
  have hr : p-1 ∣ 2^a*front p i+r := by
    change p-1 ∣ 2^a*((p-1)/2^a)+(p-1)%2^a
    rw [Nat.div_add_mod]
  have hs : p-1 ∣ 2^a*front p j+s := by
    change p-1 ∣ 2^a*((p-1)/2^b)+2^f*((p-1)%2^b)
    rw [ha,pow_add,mul_assoc,←mul_add,Nat.div_add_mod]
    exact dvd_mul_left _ _
  have diff : r≠s := by
    have hr' : r%8=4 := by
      unfold r
      rw [Nat.mod_mod_of_dvd _ (show 8 ∣ 2^a from pow_dvd_pow 2 (by omega : 3≤a))]
      omega
    have hh : ((p-1)%2^b)%8=4 := by
      rw [Nat.mod_mod_of_dvd _ (show 8 ∣ 2^b from pow_dvd_pow 2 hb)]
      omega
    have h : 8 ∣ s := Nat.mul_dvd_mul (show 2 ∣ 2^f from pow_dvd_pow 2 hf)
      (show 4 ∣ (p-1)%2^b by omega)
    omega
  have h₁ : r≤2^a := (Nat.mod_lt _ (by positivity)).le
  have h₂ : s≤2^a := by
    rw [ha,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity)).le
  intro u v hu hv D S hi hn hit
  apply (rotated hr hs diff h₁ h₂ hu hv D S hi hn hit).trans
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_right (by decide) (by unfold a;omega : a≤p.size-i)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem sparse (hb : 36≤p.size) (h8 : p%8=5) (hi : i<j) (hj : j+4≤p.size) :
    Sparse p (front p i) (front p j) (max (p.size-j) i) := by
  rcases le_total (p.size-j) i with h|h
  · rw [max_eq_right h];exact tail h8 hi hj
  rw [max_eq_left h]
  have eq (k : ℕ) : front p k=top (p-1) k := by rw [front,top,bits hb]
  rw [eq,eq]
  have hx := bits hb
  have h₁ := rise (show 0<p-1 by have := (Fact.out : p.Prime).one_lt;omega)
    (show i<(p-1).size-1 by omega)
  have h₂ : top (p-1) (i+1) ≤ top (p-1) j :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
  apply direct (h₁.trans_le h₂)
  apply (top_bound _ _).le.trans
  rw [show 4=(2:ℕ)^2 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure Grid (b : ℕ) where
  n : ℕ
  atBit : ℕ → ℕ
  inc : StrictMono atBit
  last : atBit n + 4 ≤ b

def plan (hb : 36≤p.size) (h8 : p%8=5) (g : Grid p.size) : Profile p where
  stop := g.n
  exp i := front p (g.atBit i)
  score i j := max (p.size-g.atBit j) (g.atBit i)
  length := by have h : g.n ≤ g.atBit g.n := g.inc.id_le g.n;have := g.last;omega
  cap := by
    intro i j h hj
    have := g.inc.monotone (h.le.trans hj)
    have := g.last
    omega
  bound := fun i j h hj => sparse hb h8 (g.inc h) (by
    have := g.inc.monotone hj
    have := g.last
    omega)

end BitRace.PlusTrace.Turn.Stride

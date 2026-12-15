import RaceTurnRoots

/-! 每对阶段取一个可证的差值原像上界。单段可同时使用正向和反向次数。 -/
namespace BitRace.PlusTrace.Turn
open Step Finset

def Sparse (p d e c : ℕ) : Prop :=
  ∀ (u v : ZMod p), u≠0 → v≠0 → ∀ (D : Finset (ZMod p)) (S : Finset Bits),
    Set.InjOn (base p) (↑S) → (∀ z ∈ S, base p z≠0) →
    (∀ z ∈ S, v*base p z^e-u*base p z^d ∈ D) → S.card ≤ D.card*(4*2^(p.size-c))

structure Profile (p : ℕ) where
  stop : ℕ
  exp : ℕ → ℕ
  score : ℕ → ℕ → ℕ
  length : stop ≤ p.size
  cap : ∀ i j, i<j → j≤ stop → score i j ≤ p.size
  bound : ∀ i j, i<j → j≤ stop → Sparse p (exp i) (exp j) (score i j)

variable {p i j : ℕ} [Fact p.Prime]

theorem direct {d e c : ℕ} (h : d<e) (he : e ≤ 4*2^(p.size-c)) :
    Sparse p d e c := by
  intro u v hu hv D S hi _ hit
  exact (Step.roots h hu hv D S hi hit).trans (Nat.mul_le_mul_left _ he)

def windows (b : ℕ) := (b-5)/4

def digits (p i : ℕ) := (p-1)/2^(p.size-1-2*i)

theorem bits (hb : 36≤p.size) : (p-1).size=p.size := by
  have hl : 2^(p.size-1) ≤ p-1 := by have := Solo.lower hb;omega
  have := Nat.lt_size.mpr hl
  have := Nat.size_le_size (Nat.sub_le p 1)
  omega

theorem tail (h8 : p%8=5) (hij : i<j) (hj : j≤2*windows p.size) :
    Sparse p (digits p i) (digits p j) (2*i) := by
  let a := p.size-1-2*i
  let b := p.size-1-2*j
  let f := 2*(j-i)
  have hb : 3≤b := by unfold b;unfold windows at hj;omega
  have hf : 1≤f := by unfold f;omega
  have ha : a=f+b := by unfold a b f;unfold windows at hj;omega
  let r := (p-1)%2^a
  let s := 2^f*((p-1)%2^b)
  have hr : p-1 ∣ 2^a*digits p i+r := by
    change p-1 ∣ 2^a*((p-1)/2^a)+(p-1)%2^a
    rw [Nat.div_add_mod]
  have hs : p-1 ∣ 2^a*digits p j+s := by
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
  exact (Nat.pow_le_pow_right (by decide) (by unfold a;omega : a≤p.size-2*i)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

def pair (hb : 36≤p.size) (h8 : p%8=5) : Profile p where
  stop := 2*windows p.size
  exp := digits p
  score i j := max (p.size-2*j) (2*i)
  length := by unfold windows;omega
  cap := by unfold windows;intros;omega
  bound := by
    intro i j hi hj
    rcases le_total (p.size-2*j) (2*i) with h|h
    · rw [max_eq_right h];exact tail h8 hi hj
    rw [max_eq_left h]
    have eq (k : ℕ) : digits p k=top (p-1) (2*k) := by rw [digits,top,bits hb]
    rw [eq,eq]
    have hx := bits hb
    unfold windows at hj
    have h₁ := rise (show 0<p-1 by have := (Fact.out : p.Prime).one_lt;omega)
      (show 2*i<(p-1).size-1 by omega)
    have h₂ : top (p-1) (2*i+1) ≤ top (p-1) (2*j) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
    apply direct (h₁.trans_le h₂)
    apply (top_bound _ _).le.trans
    rw [show 4=(2:ℕ)^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end BitRace.PlusTrace.Turn

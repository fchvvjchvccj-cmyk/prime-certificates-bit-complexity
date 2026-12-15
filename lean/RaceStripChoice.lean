import RaceStripCriterion

/-! 仅当两个模数合起来足够且新检查次数上限低于原窗口时改道。 -/
namespace BitRace.PlusTrace.EuclidStrip
open Band Prefix BitRace.PlusTrace.Cross

variable {n G u s : ℕ}

def via (n s u G : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    if EuclidStrip.sieve (2^(s+2)*G) n then false
    else if s=0 then true
    else decide (tail (pair (seed (pick n).1 : ZMod n) u).1 s = 0)
  else false

theorem via_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hg : Odd G) (hl : LeftRule n G) (hw : n < (2^(s+2)*G)^3) : via n s u G = true ↔ n.Prime := by
  have h : 0 < n := by omega
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have hp : 0 < G := by obtain ⟨a,ha⟩ := hg;omega
  have hu₀ : 0 < u := by obtain ⟨a,ha⟩ := hu;omega
  have hf : 4 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ s+2)
  have use := EuclidStrip.joint hf hp ((Nat.coprime_two_right.mpr hg).pow_right (s+2)) hn ho hl
  simp only [via,dite_eq_left h,fast _ hu₀]
  split
  next hs =>
    have : ¬n.Prime := fun hpr => Bool.false_ne_true ((EuclidStrip.clear hpr).symm.trans hs)
    simp [this]
  next hs =>
    have hn₀ := Bool.eq_false_iff.mpr hs
    split
    next ht =>
      subst s
      exact iff_of_true rfl ((use (four n) hw).mp hn₀)
    next =>
      rw [decide_eq_true_eq]
      refine ⟨fun ht => (use ?_ hw).mp hn₀,fun hpr => gate hpr hn ho (pick_good hpr h4)⟩
      exact fun _ hd h₂ hv => forces (a := seed (pick n).1) (u := u) hd h₂ hv ht

def useStrip (n s u G : ℕ) :=
  let L := 2^(s+2)*G
  let H := Cross.width (s+2) u G
  let C := Cross.front G ((n-1)/(2*G))
  decide (n<L^3 ∧ 2*(2*L.size+1)<H ∧ H<C)

def choose (n s u G : ℕ) :=
  if useStrip n s u G then via n s u G else Cross.choose n s u G

theorem choose_iff (hn : n+1=2^(s+2)*u) (h4 : n%4=3) (hu : Odd u)
    (hg : Odd G) (hd : G ∣ n-1) (hl : LeftRule n G) :
    EuclidStrip.choose n s u G = true ↔ n.Prime := by
  unfold EuclidStrip.choose
  split
  next h =>
    simp only [useStrip,decide_eq_true_eq] at h
    exact via_iff hn h4 hu hg hl h.1
  · exact Cross.choose_iff hn h4 hu hg hd hl

def binary {R : Type} [CommRing R] (a : R) (j : ℕ) : R :=
  if j=0 then 1 else
  let t := binary a (j/2)
  if j%2=0 then t*t else t*t*a
termination_by j
decreasing_by omega

theorem binary_eq {R : Type} [CommRing R] (a : R) (j : ℕ) : binary a j = a^j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [binary]
    split
    · subst j;simp
    rw [ih _ (by omega)]
    dsimp only
    rw [← pow_add]
    split
    · congr 1;omega
    · rw [← pow_succ];congr 1;omega

def fastRoot (n : ℕ) : ZMod n :=
  let v := binary (2:ZMod n) ((n-1)/6)
  if n%8=3 then -v else v

theorem fastRoot_eq (n : ℕ) : fastRoot n = Cross.root n := by
  simp [fastRoot,binary_eq,Cross.root]

end BitRace.PlusTrace.EuclidStrip

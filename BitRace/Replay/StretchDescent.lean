import BitRace.Replay.StretchTunnel

/-! Signed binary descent.  The pivot choice in the odd/odd case
uses only approximate high columns.  Exact parity and the matrix
update need low columns, but no comparison of two complete words. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

structure Duo where
  x : ℤ
  y : ℤ
  deriving DecidableEq

def height (a : Duo) : ℤ := max |a.x| |a.y|
def area (a : Duo) : ℤ := |a.x| * |a.y|
def odd (a : Duo) : Prop := a.x%2=1 ∨ a.y%2=1
def content (a : Duo) : ℕ := a.x.gcd a.y
def swap (a : Duo) : Duo := ⟨a.y,a.x⟩
def gap (a b : Duo) (e : ℤ) : Prop := |a.x-b.x| ≤ e ∧ |a.y-b.y| ≤ e

structure Reduced (a b : Duo) : Prop where
  same : content b = content a
  next : odd b
  top : height b ≤ height a
  bot : height a ≤ 3*height b
  shrink : 3*area b ≤ 2*area a

def cut (s : ℤ) (a : Duo) : Duo := ⟨(a.x+s*a.y)/2,a.y⟩

theorem two_odd {y : ℤ} (h : y%2=1) : Int.gcd 2 y = 1 := by
  rw [Int.gcd_eq_natAbs_gcd_natAbs]
  change Nat.Coprime 2 y.natAbs
  exact Nat.coprime_two_left.mpr (by rw [Nat.odd_iff];omega)

theorem signs {y s : ℤ} (hs : |s|≤1) : |s*y| ≤ |y| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

theorem step (a : Duo) (s : ℤ) (hs : |s|≤1) (ho : a.y%2=1)
    (he : (a.x+s*a.y)%2=0) (small : 3*|a.x+s*a.y| ≤ 4*|a.x|) :
    Reduced a (cut s a) := by
  have eq : 2*(cut s a).x=a.x+s*a.y := by
    unfold cut;dsimp;omega
  have eqabs : 2*|(cut s a).x|=|a.x+s*a.y| := by
    rw [← eq,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
  have le : |(cut s a).x| ≤ |a.x| := by linarith [abs_nonneg a.x]
  have hmin : |a.x| ≤ 2*|(cut s a).x| + |a.y| := by
    calc
      _ = |a.x+s*a.y-s*a.y| := by rw [add_sub_cancel_right]
      _ ≤ _ := by rw [eqabs];exact (abs_sub _ _).trans (add_le_add le_rfl (signs hs))
  refine ⟨?_, Or.inr ho, ?_, ?_, ?_⟩
  · change Int.gcd (cut s a).x a.y = Int.gcd a.x a.y
    rw [← Int.gcd_mul_right_left_of_gcd_eq_one (two_odd ho),eq,
      Int.gcd_add_mul_right_left]
  · exact max_le_max le le_rfl
  · change max |a.x| |a.y| ≤ 3*max |(cut s a).x| |a.y|
    have l := le_max_left |(cut s a).x| |a.y|
    have r := le_max_right |(cut s a).x| |a.y|
    exact max_le (by linarith) (by linarith [abs_nonneg a.y])
  · unfold area
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a.y)

def scaled (c : ℤ) (a : Duo) : Duo := ⟨c*a.x,c*a.y⟩

theorem close_step {a b : Duo} {e s : ℤ} (hs : |s|≤1)
    (hgap : gap a b e) (hl : 16*e ≤ height a)
    (cmp : |b.y| ≤ |b.x|) (sh : |b.x+s*b.y| ≤ |b.x|) :
    3*|a.x+s*a.y| ≤ 4*|a.x| := by
  have g1 := (abs_abs_sub_abs_le_abs_sub a.x b.x).trans hgap.1
  have g2 := (abs_abs_sub_abs_le_abs_sub a.y b.y).trans hgap.2
  have ux := (abs_le.mp g1).1
  have uy := (abs_le.mp g2).2
  have maxx : height a ≤ |a.x| + 2*e := max_le
    (by linarith [hgap.1,abs_nonneg (a.x-b.x)]) (by linarith)
  have v : |a.x+s*a.y| ≤ |b.x+s*b.y| + (e+e) := by
    calc
      _ = |b.x+s*b.y+((a.x-b.x)+s*(a.y-b.y))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans
        (add_le_add le_rfl ((abs_add_le _ _).trans
          (add_le_add hgap.1 ((signs hs).trans hgap.2))))
  linarith [abs_nonneg a.x]

def coeff (a : Duo) : ℤ := if a.x*a.y < 0 then 1 else -1

theorem orient (a : Duo) (h : |a.y| ≤ |a.x|) :
    |a.x+coeff a*a.y| ≤ |a.x| := by
  unfold coeff
  rcases le_total 0 a.x with hx|hx <;> rcases le_total 0 a.y with hy|hy
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg hx hy)),abs_of_nonneg hx]
    rw [abs_of_nonneg hx,abs_of_nonneg hy] at h
    rw [abs_le];omega
  · rw [abs_of_nonneg hx,abs_of_nonpos hy] at h
    rw [abs_of_nonneg hx,abs_le]
    split
    · omega
    · rename_i hn
      by_cases y : a.y=0
      · omega
      exact (hn (mul_neg_of_pos_of_neg (by omega) (by omega))).elim
  · rw [abs_of_nonpos hx,abs_of_nonneg hy] at h
    rw [abs_of_nonpos hx,abs_le]
    split
    · omega
    · rename_i hn
      by_cases y : a.y=0
      · omega
      exact (hn (mul_neg_of_neg_of_pos (by omega) (by omega))).elim
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hx hy)),abs_of_nonpos hx]
    rw [abs_of_nonpos hx,abs_of_nonpos hy] at h
    rw [abs_le];omega

theorem odd_step {a b : Duo} {l u e : ℤ} (hl : 0<l) (hu : 0<u)
    (ha : a.x%2=1) (hb : a.y%2=1)
    (hgap : gap (scaled l a) (scaled u b) e) (ht : 16*e ≤ l*height a)
    (cmp : |b.y| ≤ |b.x|) :
    Reduced a (cut (coeff b) a) := by
  have hs : |coeff b|≤1 := by unfold coeff; split <;> norm_num
  have cmp' : |(scaled u b).y| ≤ |(scaled u b).x| := by
    simp only [scaled,abs_mul,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left cmp hu.le
  have sh' : |(scaled u b).x + coeff b*(scaled u b).y| ≤ |(scaled u b).x| := by
    change |u*b.x+coeff b*(u*b.y)| ≤ |u*b.x|
    rw [mul_left_comm (coeff b),← mul_add,abs_mul,abs_mul,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left (orient b cmp) hu.le
  have ht' : 16*e ≤ height (scaled l a) := by
    unfold height scaled
    dsimp
    rw [abs_mul,abs_mul,abs_of_pos hl,← mul_max_of_nonneg _ _ hl.le]
    exact ht
  have h := close_step hs hgap ht' cmp' sh'
  change 3*|l*a.x+coeff b*(l*a.y)| ≤ 4*|l*a.x| at h
  rw [mul_left_comm (coeff b),← mul_add,abs_mul,abs_mul,abs_of_pos hl,
    mul_left_comm 3,mul_left_comm 4] at h
  apply step a _ hs hb _ (le_of_mul_le_mul_left h hl)
  unfold coeff
  split <;> omega

theorem even_step (a : Duo) (ha : a.x%2=0) (hb : a.y%2=1) :
    Reduced a (cut 0 a) := by
  exact step a _ (by norm_num) hb (by simpa using ha)
    (by simp;linarith [abs_nonneg a.x])

theorem reflect {a b : Duo} (h : Reduced (swap a) (swap b)) : Reduced a b := by
  rcases h with ⟨hc,ho,ht,hb,hs⟩
  exact ⟨by simpa only [content,swap,Int.gcd_comm b.y,Int.gcd_comm a.y] using hc,
    Or.symm ho,by simpa only [height,swap,max_comm |b.y|,max_comm |a.y|] using ht,
    by simpa only [height,swap,max_comm |a.y|,max_comm |b.y|] using hb,
    by simpa only [area,swap,mul_comm |a.y|,mul_comm |b.y|] using hs⟩

end BitRace.PowerClass.Stretch.Sparse.Descend

namespace BitRace.PowerClass.Stretch.Sparse.Descend

structure Pick where
  second : Bool
  k : ℤ

def act (p : Pick) (a : Duo) : Duo :=
  if p.second then swap (cut p.k (swap a)) else cut p.k a

def choose (lo hi : Duo) : Pick :=
  if lo.x%2=0 then ⟨false,0⟩ else
    if lo.y%2=0 then ⟨true,0⟩ else
      if |hi.y| ≤ |hi.x| then ⟨false,coeff hi⟩ else ⟨true,coeff (swap hi)⟩

theorem pick_small (lo hi : Duo) : |(choose lo hi).k| ≤ 1 := by
  unfold choose coeff
  split_ifs <;> norm_num

theorem pick_exact {lo hi a : Duo} (hx : lo.x%2=a.x%2) (hy : lo.y%2=a.y%2) :
    let p := choose lo hi
    if p.second then (a.y+p.k*a.x)%2=0 else (a.x+p.k*a.y)%2=0 := by
  unfold choose coeff swap
  split_ifs <;> dsimp <;> omega

theorem pick_run {a lo hi : Duo} {c u e : ℤ} (hc : 0<c) (hu : 0<u)
    (hx : lo.x%2=a.x%2) (hy : lo.y%2=a.y%2) (ho : odd a)
    (hg : gap (scaled c a) (scaled u hi) e) (ht : 16*e ≤ c*height a) :
    Reduced a (act (choose lo hi) a) := by
  unfold choose
  unfold odd at ho
  split
  · exact even_step a (by omega) (by omega)
  split
  · apply reflect
    exact even_step (swap a) (by change a.y%2=0;omega) (by change a.x%2=1;omega)
  split
  · exact odd_step hc hu (by omega) (by omega) hg ht (by assumption)
  · apply reflect
    apply odd_step hc hu (by change a.y%2=1;omega) (by change a.x%2=1;omega)
      (show gap (scaled c (swap a)) (scaled u (swap hi)) e from ⟨hg.2,hg.1⟩)
    · simpa only [height,swap,max_comm |a.x|] using ht
    · exact le_of_not_ge (by assumption)

end BitRace.PowerClass.Stretch.Sparse.Descend

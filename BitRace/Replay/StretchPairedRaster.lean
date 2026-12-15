import BitRace.Replay.StretchPairedMeter

/-!
Exact compression of all quotient carries into two integers. The half-open
interval convention is part of the certificate: in particular a point on
a grid line takes the upper value. No continuity, perturbation or rounding
of a real-valued parameter is assumed. K is fixed before input.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Raster

open Horner Finset

variable {K d u v : ℕ} {q : Table K}

def Realizes (q : Table K) (d u v : ℕ) :=
  0<d ∧ v≤d ∧ ∀ r : Guess K, (q r).val=(u+r.val*v)/d

def Affine (q : Table K) := ∃ d u v, Realizes q d u v

theorem start (K : ℕ) : Affine (Horner.initial K) := by
  refine ⟨1,0,1,by decide,le_rfl,?_⟩
  intro r
  simp [Horner.initial]

theorem transition (h : Affine q) (a x n l : Block K) :
    Affine (shift a x n l q) := by
  obtain ⟨D,U,V,pos,slope,h⟩ := h
  let b := 2^K
  let y := b-1-n.val
  let z := l.val+a.val*x.val
  have bp : 0<b := Nat.two_pow_pos _
  refine ⟨D*b,U+z*D,V+y*D,Nat.mul_pos pos bp,?_,?_⟩
  · have yt : y+1≤b := by unfold y;omega
    have t := Nat.mul_le_mul_right D yt
    rw [Nat.succ_mul,Nat.mul_comm b D] at t
    omega
  intro r
  change ((q r).val+l.val+a.val*x.val+r.val*y)/b=_
  rw [h,show U+z*D+r.val*(V+y*D) = (U+r.val*V)+(z+r.val*y)*D by ring,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ pos]
  unfold z
  rw [← Nat.add_assoc,← Nat.add_assoc]

def grid (K : ℕ) := (2*2^K)^2

theorem positive (K : ℕ) : 0<grid K := by unfold grid;positivity

abbrev Lower (q : Table K) (m c : ℕ) :=
  ∀ i j : Guess K, j.val ≤ i.val →
    m*(q i).val<m*((q j).val+1)+(i.val-j.val)*c

theorem bounds (h : Realizes q d u v) (i j : Guess K) (le : j.val ≤ i.val) :
    d*(q i).val<d*((q j).val+1)+(i.val-j.val)*v ∧
    d*(q j).val+(i.val-j.val)*v<d*((q i).val+1) := by
  have lo (r : Guess K) := (Nat.le_div_iff_mul_le h.1).mp (h.2.2 r).le
  have hi (r : Guess K) := (Nat.div_lt_iff_lt_mul h.1).mp
    (show (u+r.val*v)/d<(q r).val+1 by rw [← h.2.2 r];omega)
  have t := congrArg (·*v) (Nat.sub_add_cancel le)
  rw [Nat.add_mul] at t
  constructor
  · linarith only [lo i,hi j,t]
  linarith only [lo j,hi i,t]

def choices (q : Table K) :=
  (range (grid K+1)).filter fun c => Lower q (grid K) c

def slope (q : Table K) :=
  if h : (choices q).Nonempty then (choices q).min' h else 0

theorem cap (q : Table K) : slope q≤grid K := by
  unfold slope
  split
  · rename_i h
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (min'_mem _ h)).1)
  exact Nat.zero_le _

theorem smallest (h : Realizes q d u v) :
    Lower q (grid K) (slope q) ∧ ∀ c, c<slope q → ¬ Lower q (grid K) c := by
  have ok : (choices q).Nonempty := by
    refine ⟨grid K,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),?_⟩⟩
    intro i j le
    have t := (bounds h i j le).1
    have a : d*(q i).val<d*((q j).val+1+(i.val-j.val)) := by
      linarith only [t,Nat.mul_le_mul_left (i.val-j.val) h.2.1]
    have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left a) (positive K)
    rwa [Nat.mul_add (grid K) _ (i.val-j.val),Nat.mul_comm (grid K) (i.val-j.val)] at b
  have mem : slope q ∈ choices q := by
    rw [slope,dite_eq_left ok]
    exact min'_mem _ _
  refine ⟨(mem_filter.mp mem).2,?_⟩
  intro c lt good
  have small := lt.trans_le (cap q)
  have cm : c ∈ choices q := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_lt small),good⟩
  rw [slope,dite_eq_left ok] at lt
  exact (not_le.mpr lt) (min'_le _ _ cm)

theorem squeeze {m c r l x y z w : ℕ} (lr : l*r<m) (lp : 0<l) (rp : 0<r)
    (lo : d*x<d*y+l*v) (hi : d*z+r*v<d*w)
    (fail : m*y+l*c≤m*x) : m*z+r*(c+1)<m*w := by
  have both : d*(x*r+z*l)<d*(y*r+w*l) := by
    linarith only [Nat.mul_lt_mul_of_pos_right lo rp,Nat.mul_lt_mul_of_pos_right hi lp]
  have gap : x*r+z*l+1≤y*r+w*l := Nat.lt_of_mul_lt_mul_left both
  have a := Nat.mul_le_mul_left m gap
  have b := Nat.mul_le_mul_right r fail
  have pos : l*(m*z+r*(c+1))<l*(m*w) := by linarith only [a,b,lr]
  exact Nat.lt_of_mul_lt_mul_left pos

theorem reverse (h : Realizes q d u v) (i j : Guess K) (le : j.val ≤ i.val) :
    grid K*(q j).val+(i.val-j.val)*slope q<grid K*((q i).val+1) := by
  have hi := (bounds h i j le).2
  have strict : d*(q j).val<d*((q i).val+1) := by omega
  have b := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left strict) (positive K)
  by_cases eq : i.val=j.val
  · simpa only [eq,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using b
  have rp : 0 < i.val-j.val := by omega
  cases hc : slope q with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using b
  | succ c =>
    have bad := (smallest h).2 c (by omega)
    simp only [Lower,not_forall,not_lt] at bad
    obtain ⟨a,b',ab,fail⟩ := bad
    have lp : 0<a.val-b'.val := by
      by_contra weak
      have e : a=b' := Fin.ext (by omega)
      subst a
      rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero,Nat.mul_succ] at fail
      have := positive K
      omega
    have lr : (a.val-b'.val)*(i.val-j.val)<grid K := by
      rw [grid,sq]
      exact Nat.mul_lt_mul_of_lt_of_lt ((Nat.sub_le _ _).trans_lt a.isLt)
        ((Nat.sub_le _ _).trans_lt i.isLt)
    exact squeeze lr lp rp (bounds h a b' ab).1 hi fail

theorem cross (h : Realizes q d u v) (i j : Guess K) :
    grid K*(q i).val+j.val*slope q < grid K*((q j).val+1)+i.val*slope q := by
  rcases le_total j.val i.val with t|t
  · have a := (smallest h).1 i j t
    have b := congrArg (·*slope q) (Nat.sub_add_cancel t)
    rw [Nat.add_mul] at b
    omega
  have a := reverse h j i t
  have b := congrArg (·*slope q) (Nat.sub_add_cancel t)
  rw [Nat.add_mul] at b
  omega

def bias (q : Table K) :=
  univ.sup fun r : Guess K => grid K*(q r).val-r.val*slope q

theorem fits (q : Table K) : bias q<grid K*(4*2^K) := by
  apply (Finset.sup_lt_iff (show (⊥ : ℕ)<grid K*(4*2^K) from
    Nat.mul_pos (positive K) (by positivity))).mpr
  intro r _
  exact (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_left (q r).isLt (positive K))

theorem interval (h : Realizes q d u v) (r : Guess K) :
    grid K*(q r).val ≤ bias q+r.val*slope q ∧
    bias q+r.val*slope q < grid K*((q r).val+1) := by
  constructor
  · rw [← Nat.sub_le_iff_le_add]
    exact Finset.le_sup (f:=fun i : Guess K => grid K*(q i).val-i.val*slope q) (mem_univ r)
  have zero := cross h 0 r
  rw [Fin.val_zero,Nat.zero_mul,Nat.add_zero] at zero
  have pos : (⊥ : ℕ) < grid K*((q r).val+1)-r.val*slope q := by
    change 0 < _
    omega
  rw [← Nat.lt_sub_iff_add_lt]
  apply (Finset.sup_lt_iff pos).mpr
  intro i _
  have t := cross h i r
  omega

abbrev Tiny (K : ℕ) := Fin (grid K+1) × Fin (grid K*(4*2^K))

def pack (q : Table K) : Tiny K :=
  (⟨slope q,Nat.lt_succ_of_le (cap q)⟩,⟨bias q,fits q⟩)

def unpack (s : Tiny K) : Table K := fun r =>
  ⟨((s.2.val+r.val*s.1.val)/grid K)%(4*2^K),Nat.mod_lt _ (by positivity)⟩

theorem exactRead (h : Affine q) : unpack (pack q) = q := by
  obtain ⟨d,u,v,h⟩ := h
  funext r
  obtain ⟨l,g⟩ := interval h r
  rw [Nat.mul_comm (grid K)] at l g
  have a := (Nat.le_div_iff_mul_le (positive K)).mpr l
  have b := (Nat.div_lt_iff_lt_mul (positive K)).mpr g
  apply Fin.ext
  change ((bias q+r.val*slope q)/grid K)%(4*2^K) = _
  rw [show (bias q+r.val*slope q)/grid K=(q r).val by omega,Nat.mod_eq_of_lt (q r).isLt]

theorem compact (K : ℕ) :
    Fintype.card (Tiny K) ≤ 80*(2^K)^5 ∧ 80*(2^K)^5 ≤ 2^(5*K+7) := by
  change Fintype.card (Fin (grid K+1) × Fin (grid K*(4*2^K))) ≤ _ ∧ _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,grid,
    pow_add,mul_comm 5 K,pow_mul]
  have b := Nat.two_pow_pos K
  have s : 1 ≤ (2^K)^2 := Nat.one_le_pow _ _ b
  constructor
  · linarith only [Nat.mul_le_mul_right ((2^K)^3) s]
  exact (Nat.mul_le_mul_right _ (show 80≤2^7 by decide)).trans_eq (Nat.mul_comm _ _)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Raster

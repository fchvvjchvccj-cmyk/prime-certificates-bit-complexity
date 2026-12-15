import RaceStripProbe

/-! r 与带符号的 qn 模 L 同余时，把线性式提升到模 L²。 -/
namespace BitRace.PlusTrace.EuclidStrip
variable {n A B r q L : ℕ} {p : Bool}

def signed (p : Bool) (q : ℕ) : ℤ := if p then q else -(q:ℤ)
def Align (L n r q : ℕ) (p : Bool) := (r : ℤ) ≡ signed p q*n [ZMOD (L:ℤ)]
def base (L n r q : ℕ) (p : Bool) :=
  (((r:ℤ)+signed p q*n) % (L:ℤ)^2).toNat

def row (L n r q : ℕ) (p : Bool) :=
  let z := base L n r q p
  probe n (L^2) r q p z || probe n (L^2) r q p (z+L^2)

theorem liftForm (hn : n=A*B) (hd : L ∣ A-1) (ha : 1<A) (hr : Align L n r q p) :
    (r:ℤ)*A + signed p q*B ≡ (r:ℤ) + signed p q*n [ZMOD (L:ℤ)^2] := by
  obtain ⟨x,hx⟩ := hd
  have he : (A:ℤ)=1+L*(x:ℤ) := by exact_mod_cast (show A=1+L*x by omega)
  have he' : (n:ℤ)=A*(B:ℤ) := by exact_mod_cast hn
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hr
  rw [he',he] at hw
  rw [Int.modEq_iff_dvd,he',he]
  refine ⟨(x:ℤ)*(w-signed p q*x*B),?_⟩
  linear_combination (L:ℤ)*x*hw

theorem residue (hn : n=A*B) (hd : L ∣ A-1) (ha : 1<A) (hr : Align L n r q p)
    (hv : q*B < L^2) :
    target p (L^2) (r*A) (q*B) % (L^2) = base L n r q p := by
  have h : (target p (L^2) (r*A) (q*B) : ℤ) ≡
      (r:ℤ)*A + signed p q*B [ZMOD (L:ℤ)^2] := by
    cases p
    · simp only [target,Bool.false_eq_true,ite_false,signed]
      rw [Nat.cast_sub (by omega : q*B ≤ r*A+L^2),Int.modEq_iff_dvd]
      push_cast
      exact ⟨-1,by ring⟩
    · simp [target,signed]
  have hw := h.trans (liftForm hn hd ha hr)
  unfold Int.ModEq at hw
  unfold base
  rw [← hw,← Nat.cast_pow,← Int.natCast_emod,Int.toNat_natCast]

theorem caught (hn : n=A*B) (hd : L ∣ A-1) (ha : 1<A) (hb : 1<B)
    (hq : 0<q) (hr : Align L n r q p) (hu : r*A<L^2) (hv : q*B<L^2) :
    row L n r q p = true := by
  have ht := found hq ha hb hn (r := r) rfl rfl hv p
  let z := target p (L^2) (r*A) (q*B)
  have hz : z<2*L^2 := by unfold z target;split <;> omega
  have he : z%(L^2)=base L n r q p := residue hn hd ha hr hv
  simp only [row,Bool.or_eq_true]
  by_cases hl : z<L^2
  · left;rw [← he,Nat.mod_eq_of_lt hl];exact ht
  · right
    rw [Nat.mod_eq_sub_mod (by omega : L^2 ≤ z),Nat.mod_eq_of_lt (by omega : z-L^2<L^2)] at he
    rw [show base L n r q p+L^2=z by omega]
    exact ht

theorem clearRow (hp : n.Prime) : row L n r q p=false := by
  simp [row,clearProbe hp]

end BitRace.PlusTrace.EuclidStrip

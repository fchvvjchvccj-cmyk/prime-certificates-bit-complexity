import BitRace.EF.Criterion.SingleOrbit

/-! 在边长 2h 的方格中删去两个角。把三块 h×h 网格放入余下区域，
    先按除以两个位数的余数分组，再比较幂余数。这样不需要实数对数或面积近似。 -/

namespace BitRace.EF.Criterion.Single.Hexagon

open UniformPair UniformPair.Single

abbrev Slot (h : ℕ) := Fin 3 × Grid h

variable {h u p r n b t a d i j : ℕ}

def pos (s : Slot h) : ℕ × ℕ :=
  let i := s.2.1.val
  let j := s.2.2.val
  if s.1.val = 0 then (h+i,j) else
  if s.1.val = 1 then (i,h+j) else
  if i+j < h then (h+i,h+j) else (i,j)

theorem bounds (s : Slot h) :
    (pos s).1 < 2*h ∧ (pos s).2 < 2*h ∧
    h ≤ (pos s).1 + (pos s).2 ∧ (pos s).1 + (pos s).2 < 3*h := by
  unfold pos
  dsimp only
  split_ifs <;> dsimp only <;> omega

theorem inj : Function.Injective (pos (h := h)) := by
  rintro ⟨k,i,j⟩ ⟨l,x,y⟩ e
  simp only [pos] at e
  have he : k.val = l.val ∧ i.val = x.val ∧ j.val = y.val := by
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  exact Prod.ext (Fin.ext he.1) (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))

theorem gap (s w : Slot h) :
    ((pos s).1 - (pos w).1) + ((pos s).2 - (pos w).2) < 2*h := by
  have := bounds s
  have := bounds w
  omega

def scale (b t : ℕ) := (b+1)*((3*t).sqrt+1)/6+1

theorem size_add (hu : 2 ≤ u) (hp : 2 ≤ p) (e : u*p = n) :
    2 ≤ u.size ∧ 2 ≤ p.size ∧ u.size+p.size ≤ n.size + 1 := by
  have hx : 2 ≤ u.size := Nat.lt_size.mpr hu
  have hy : 2 ≤ p.size := Nat.lt_size.mpr hp
  have hl := Nat.mul_le_mul
    (Nat.lt_size.mp (by omega : u.size-1 < u.size))
    (Nat.lt_size.mp (by omega : p.size-1 < p.size))
  rw [e,← pow_add,← Nat.lt_size] at hl
  omega

theorem capacity (hf : a+d ≤ b+1) :
    a*d*t < 3*scale b t*scale b t := by
  have h₁ : 4*(a*d) ≤ (b+1)^2 := by nlinarith [sq_nonneg ((a:ℤ)-d)]
  have h₂ : (b+1)*((3*t).sqrt+1) < 6*scale b t := by unfold scale; omega
  have h₃ : 3*t < ((3*t).sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h₄ := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  rw [mul_pow] at h₄
  nlinarith only [Nat.mul_le_mul_right (3*t) h₁,
    Nat.mul_le_mul_left ((b+1)^2) h₃.le,h₄]

def diff (x y : Grid r) : Grid r :=
  (⟨x.1.val-y.1.val,by omega⟩,⟨x.2.val-y.2.val,by omega⟩)

theorem diff_ne {x y : Grid r} (hne : x ≠ y) : diff x y ≠ diff y x := by
  intro e
  have he := congrArg (fun z : Grid r => (z.1.val,z.2.val)) e
  simp only [diff,Prod.mk.injEq] at he
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem diff_mod (cop : r.Coprime (u*p)) (x y : Grid r)
    (e : exponent u p x ≡ exponent u p y [MOD r]) :
    exponent u p (diff x y) ≡ exponent u p (diff y x) [MOD r] := by
  have h₁ := cop.of_dvd_right (dvd_mul_right u p)
  have h₂ := cop.of_dvd_right (dvd_mul_left p u)
  have f (v w : Grid r) :
      u^(min v.1.val w.1.val) * p^(min v.2.val w.2.val) * exponent u p (diff v w) =
      exponent u p v := by
    simp only [exponent,diff]
    rw [mul_mul_mul_comm,← pow_add,← pow_add,
      show min v.1.val w.1.val+(v.1.val-w.1.val) = v.1.val by omega,
      show min v.2.val w.2.val+(v.2.val-w.2.val) = v.2.val by omega]
  apply Nat.ModEq.cancel_left_of_coprime
    ((h₁.pow_right (min x.1.val y.1.val)).mul_right (h₂.pow_right (min x.2.val y.2.val)))
  rw [f x y,min_comm x.1.val y.1.val,min_comm x.2.val y.2.val,f y x]
  exact e

theorem div_bound (ha : 2 ≤ a) (hr : h ≤ r) (hi : i < 2*h) : i / a < r := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact hi.trans_le (by nlinarith)

def index (ha : 2 ≤ a) (hd : 2 ≤ d) (hr : h ≤ r) (s : Slot h) : Grid r :=
  (⟨(pos s).1/a,div_bound ha hr (bounds s).1⟩,
    ⟨(pos s).2/d,div_bound hd hr (bounds s).2.1⟩)

theorem gap_cost (a i j : ℕ) (e : i%a = j%a) :
    a*(i/a - j/a) = i-j := by
  have hi := Nat.mod_add_div i a
  have hj := Nat.mod_add_div j a
  rw [Nat.mul_sub]
  omega

theorem below (ha : 2 ≤ u.size) (hd : 2 ≤ p.size) (hr : h ≤ r) (s w : Slot h)
    (ex : (pos s).1%u.size = (pos w).1%u.size)
    (ey : (pos s).2%p.size = (pos w).2%p.size) :
    exponent u p (diff (index ha hd hr s) (index ha hd hr w)) < 2^(2*h) := by
  simp only [exponent,diff,index]
  apply lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_size_self u).le _)
    (Nat.pow_le_pow_left (Nat.lt_size_self p).le _))
  rw [← pow_mul,← pow_mul,← pow_add,gap_cost _ _ _ ex,gap_cost _ _ _ ey]
  exact Nat.pow_lt_pow_right (by decide) (gap s w)

theorem meet (hu : 2 ≤ u) (hp : 2 ≤ p) (e : u*p=n) (cop : r.Coprime n)
    (ht : t = (points u p r).card) (hscale : h = scale n.size t) (hr : h ≤ r) :
    ∃ x y : Grid r, x ≠ y ∧ exponent u p x ≡ exponent u p y [MOD r] ∧
      exponent u p x < 2^(2*h) ∧ exponent u p y < 2^(2*h) := by
  obtain ⟨ha,hd,hf⟩ := size_add hu hp e
  let id := index ha hd hr
  let f (s : Slot h) : (Fin u.size × Fin p.size) × ↥(points u p r) :=
    ((⟨_,Nat.mod_lt (pos s).1 (by omega)⟩,⟨_,Nat.mod_lt (pos s).2 (by omega)⟩),
      ⟨exponent u p (id s) % r, Finset.mem_image.mpr ⟨id s,Finset.mem_univ _,rfl⟩⟩)
  have hcap : Fintype.card ((Fin u.size × Fin p.size) × ↥(points u p r)) <
      Fintype.card (Slot h) := by
    simp only [Slot,Grid,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,← ht,← mul_assoc,hscale]
    exact capacity hf
  obtain ⟨s,w,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcap
  have hx : (pos s).1%u.size = (pos w).1%u.size := congrArg (fun v => v.1.1.val) he
  have hy : (pos s).2%p.size = (pos w).2%p.size := congrArg (fun v => v.1.2.val) he
  have hz : exponent u p (id s) ≡ exponent u p (id w) [MOD r] := congrArg (fun v : (Fin u.size × Fin p.size) × ↥(points u p r) => v.2.val) he
  have hi : id s ≠ id w := by
    intro eq
    have es := congrArg (fun z : Grid r => (z.1.val,z.2.val)) eq
    simp only [id,index,Prod.mk.injEq] at es
    apply ne
    apply inj
    apply Prod.ext
    · exact (Nat.mod_add_div (pos s).1 u.size).symm.trans (by rw [hx,es.1,Nat.mod_add_div])
    · exact (Nat.mod_add_div (pos s).2 p.size).symm.trans (by rw [hy,es.2,Nat.mod_add_div])
  exact ⟨_,_,diff_ne hi,diff_mod (by rw [e]; exact cop) _ _ hz,
    below ha hd hr _ _ hx hy,below ha hd hr _ _ hx.symm hy.symm⟩

end BitRace.EF.Criterion.Single.Hexagon

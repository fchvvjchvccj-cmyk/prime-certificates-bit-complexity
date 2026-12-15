import BitRace.Replay.StretchDescent

/-! The signed transformations are chosen in finite control from a
single low word and a short high window, independently of the number
of columns. A matrix row is stored without its dyadic denominator. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

structure Map2 where
  top : Duo
  bot : Duo

def dot (r a : Duo) := r.x*a.x + r.y*a.y
def weight (r : Duo) := |r.x| + |r.y|
def unit2 : Map2 := ⟨⟨1,0⟩,⟨0,1⟩⟩
def app (m : Map2) (a : Duo) : Duo := ⟨dot m.top a,dot m.bot a⟩
def row (r s : Duo) (w : ℤ) : Duo := ⟨r.x+w*s.x,r.y+w*s.y⟩
def update (p : Pick) (m : Map2) : Map2 :=
  if p.second then ⟨scaled 2 m.top,row m.bot m.top p.k⟩
  else ⟨row m.top m.bot p.k,scaled 2 m.bot⟩
def bounded (m : Map2) (c : ℤ) : Prop := weight m.top ≤ c ∧ weight m.bot ≤ c

def divide (c : ℤ) (a : Duo) : Duo := ⟨a.x/c,a.y/c⟩

theorem row_bound {r s : Duo} {w c : ℤ} (hw : |w|≤1) (hr : weight r≤c)
    (hs : weight s≤c) : weight (row r s w) ≤ 2*c := by
  unfold weight at *
  change |r.x+w*s.x| + |r.y+w*s.y| ≤ 2*c
  linarith [abs_add_le r.x (w*s.x),abs_add_le r.y (w*s.y),
    signs (y:=s.x) hw,signs (y:=s.y) hw]

theorem doubled {r : Duo} {c : ℤ} (hr : weight r≤c) : weight (scaled 2 r)≤2*c := by
  unfold weight scaled
  simp only [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),← mul_add]
  exact mul_le_mul_of_nonneg_left hr (by decide)

theorem update_bound {m : Map2} {c : ℤ} (h : bounded m c) {p : Pick}
    (hp : |p.k| ≤ 1) : bounded (update p m) (2*c) := by
  unfold update;split
  · exact ⟨doubled h.1,row_bound hp h.2 h.1⟩
  · exact ⟨row_bound hp h.1 h.2,doubled h.2⟩

theorem update_eq {m : Map2} {c : ℤ} {a b : Duo} {p : Pick}
    (h : app m a=scaled c b)
    (he : if p.second then (b.y+p.k*b.x)%2=0 else (b.x+p.k*b.y)%2=0) :
    app (update p m) a=scaled (2*c) (act p b) := by
  have hx : dot m.top a = c*b.x := congrArg Duo.x h
  have hy : dot m.bot a = c*b.y := congrArg Duo.y h
  unfold dot at hx hy
  unfold act update
  split <;> rename_i hp
  · rw [ite_eq_left hp] at he
    have e : 2*((b.y+p.k*b.x)/2)=b.y+p.k*b.x := by omega
    simp only [app,scaled,dot,row,cut,swap,Duo.mk.injEq]
    exact ⟨by linear_combination 2*hx,by linear_combination hy + p.k*hx - c*e⟩
  · rw [ite_eq_right hp] at he
    have e : 2*((b.x+p.k*b.y)/2)=b.x+p.k*b.y := by omega
    simp only [app,scaled,dot,row,cut,Duo.mk.injEq]
    exact ⟨by linear_combination hx + p.k*hy - c*e,by linear_combination 2*hy⟩

def reveals (d : ℤ) (a lo : Duo) : Prop := d ∣ a.x-lo.x ∧ d ∣ a.y-lo.y

theorem parity {a lo : Duo} {d b : ℤ} (r : Duo) (hc : 0<d)
    (low : reveals (2*d) a lo) (h : dot r a=d*b) :
    (dot r lo/d)%2=b%2 := by
  rcases low with ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have q : dot r lo=d*(b-2*(r.x*x+r.y*y)) := by
    unfold dot at *
    linear_combination h-r.x*hx-r.y*hy
  rw [q,Int.mul_ediv_cancel_left _ (ne_of_gt hc)]
  omega

theorem hi_error {a hi : Duo} {d u e : ℤ} {r : Duo} (he : 0≤e)
    (h : weight r ≤ d) (good : gap a (scaled u hi) e) :
    |dot r a-u*dot r hi| ≤ d*e := by
  have f (x y z : ℤ) (le : |x-u*y|≤e) : |z*(x-u*y)| ≤ |z| * e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left le (abs_nonneg _)
  calc
    _ = |r.x*(a.x-u*hi.x)+r.y*(a.y-u*hi.y)| := by unfold dot;congr 1;ring
    _ ≤ |r.x| * e+|r.y| * e := (abs_add_le _ _).trans
      (add_le_add (f _ _ _ good.1) (f _ _ _ good.2))
    _ ≤ _ := by rw [← add_mul];exact mul_le_mul_of_nonneg_right h he

theorem hi_update {a hi : Duo} {d u e : ℤ} {m : Map2} (he : 0≤e)
    (h : bounded m d) (good : gap a (scaled u hi) e) :
    gap (app m a) (scaled u (app m hi)) (d*e) :=
  ⟨hi_error he h.1 good,hi_error he h.2 good⟩

end BitRace.PowerClass.Stretch.Sparse.Descend

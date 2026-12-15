import RaceTurnMake

/-! 随机字和证书分离。单因子入口输出定长阶证书，其他输入保留原重放字。 -/
namespace BitRace.PlusTrace.Turn.Order
open Solo

def select (n : ℕ) := match Step.rescue n with
  | some c => some c
  | none => Solo.select n

theorem route {n : ℕ} {c : Job} (he : select n=some c) :
    Valid n c ∧ ∀ a, Step.judge n a=Solo.test n c a := by
  unfold select at he
  cases hh : Step.rescue n with
  | none =>
    rw [hh] at he
    exact ⟨(selected he).2.1,fun _ => by simp [Step.judge,hh,Solo.accept,
      show Solo.select n=some c from he]⟩
  | some w =>
    rw [hh] at he
    cases he
    exact ⟨(Step.rescued hh).2.2.1,fun _ => by simp [Step.judge,hh]⟩

def pack : ℕ → ℕ → Bits
  | 0,_ => []
  | w+1,y => decide (y%2=1) :: pack w (y/2)

theorem size (w y : ℕ) : (pack w y).length=w := by
  induction w generalizing y with
  | zero => rfl
  | succ w ih => simp [pack,ih]

theorem unpack {w y : ℕ} (hy : y<2^w) : Duo.read (pack w y)=y := by
  induction w generalizing y with
  | zero => simp [pack,Duo.read];omega
  | succ w ih =>
    rw [pow_succ] at hy
    rw [pack,Duo.read,ih (by omega : y/2<2^w)]
    by_cases h : y%2=1
    · simp [h];omega
    · simp [h];omega

def block (D n : ℕ) := min (max D 1) n.size

def issue (D n : ℕ) (z : Bits) : Option Bits :=
  if z.length=Step.width n then
    match Order.select n with
    | some c => (make n c (block D n) (Duo.read z+1)).map (pack n.size)
    | none => if Step.judge n (Duo.read z+1) then some z else none
  else none

def accept (D n : ℕ) (z : Bits) :=
  match Order.select n with
  | some c => verify n c.q c.j (block D n) z
  | none => decide (z.length=Step.width n) && Step.judge n (Duo.read z+1)

variable {n D : ℕ} {z y : Bits}

theorem exactHit (hz : z.length=Step.width n) :
    (issue D n z).isSome=Step.judge n (Duo.read z+1) := by
  rw [issue,ite_eq_left hz]
  cases he : Order.select n with
  | none => cases Step.judge n (Duo.read z+1) <;> rfl
  | some c =>
    obtain ⟨h,hh⟩ := route he
    have := h.large
    rw [Option.isSome_map,same (by omega),hh]

theorem passes (h : issue D n z=some y) : Order.accept D n y=true := by
  unfold issue at h
  split at h
  next hz =>
    unfold Order.accept
    cases he : Order.select n with
    | none =>
      simp only [he] at h
      split at h
      next hj => cases h;simp [hz,hj]
      · contradiction
    | some c =>
      simp only [he] at h
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
      have hc := (route he).1
      have ht := Nat.size_pos.mpr (lt_trans Nat.zero_lt_one hc.large)
      have hx := verified (D:=block D n) hc (by unfold block;omega) (min_le_right _ _) hv
      have hy := (check_iff.mp hx).1.2.2.2.2.2.2.2
      change verify n c.q c.j (block D n) (pack n.size v)=true
      rw [verify,size,ite_eq_left rfl,unpack (hy.trans (Nat.lt_size_self n))]
      exact hx
  · contradiction

theorem safe (h : Order.accept D n y=true) :
    n.Prime ∧ 0<y.length ∧ y.length ≤ budget n.size := by
  unfold Order.accept at h
  split at h
  next =>
    obtain ⟨hp,hl,_⟩ := accepted h
    rw [hl]
    exact ⟨hp,Nat.size_pos.mpr hp.pos,by unfold budget;nlinarith⟩
  · obtain ⟨hl,hh⟩ := Bool.and_eq_true _ _ |>.mp h
    have he := (Step.bounds n).2.trans ((Fold.bounds n).2.trans (length_bound n).2)
    rw [of_decide_eq_true hl]
    exact ⟨Step.safe hh,(Step.bounds n).1,by unfold budget;nlinarith [show Step.width n≤n.size+1 by omega]⟩

theorem complete (hp : n.Prime) (D : ℕ) :
    ∃ z y : Bits, z.length=Step.width n ∧ issue D n z=some y ∧ Order.accept D n y=true := by
  obtain ⟨a,ha,he⟩ := Step.witness hp
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ha
  obtain ⟨z,hz,hr⟩ := Duo.encode (by omega : a-1<2^Step.width n)
  have hi : (issue D n z).isSome=true := by rw [exactHit hz,hr,Nat.sub_add_cancel hl,he]
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hi
  exact ⟨z,y,hz,hy,passes hy⟩

end BitRace.PlusTrace.Turn.Order

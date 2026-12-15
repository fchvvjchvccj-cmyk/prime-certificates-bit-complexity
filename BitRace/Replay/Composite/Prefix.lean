import BitRace.Replay.Composite.JointPath

/-! 新调度使用高位在先的短字。丢弃全零高前缀时只拒绝该次尝试。 -/
namespace BitRace.Replay.Composite.ShortWord.Prefix

open BitRace.Replay.Composite.Dyadic
noncomputable section

variable {d w i n a : ℕ} {V A : Type}

def high : ℕ → ℕ → ℕ → Bits
  | 0,_,_ => []
  | t+1,b,x => decide (2^(b-1) ≤ x) :: high t (b-1) (x%2^(b-1))

theorem small (hd : d ≤ w) (hi : i < 2^w) :
    high d w i = List.replicate d false ↔ i < 2^(w-d) := by
  induction d generalizing w i with
  | zero => simp [high,hi]
  | succ d ih =>
    rw [high,List.replicate_succ,List.cons.injEq,decide_eq_false_iff_not,not_le,
      ih (by omega) (Nat.mod_lt _ (by positivity)),
      show w-1-d=w-(d+1) by omega]
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show w-(d+1) ≤ w-1 by omega)
    constructor
    · rintro ⟨h,h'⟩
      rwa [Nat.mod_eq_of_lt h] at h'
    · intro h
      exact ⟨h.trans_le hl,by rwa [Nat.mod_eq_of_lt (h.trans_le hl)]⟩

theorem tiny (hb : 24*d ≤ n.size) (ha : a = 1+i) (hc : a^3 ≤ n+1) :
    high d (width n.size) i = List.replicate d false := by
  have h := Nat.size_le.mp (le_refl n.size)
  have hw : n.size ≤ (width n.size-d)*3 := by unfold width; omega
  have hi : i < 2^(width n.size-d) := by
    by_contra! h'
    have hs := Nat.pow_lt_pow_left (show 2^(width n.size-d) < a by omega) (by decide : 3 ≠ 0)
    rw [← pow_mul] at hs
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  exact (small (by unfold width; omega : d ≤ width n.size)
    (hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))).mpr hi

abbrev State (d : ℕ) (V : Type) := V ⊕ Fin (d+1)

def lift : Cmd V → Cmd (State d V)
  | .halt ok => .halt ok
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v q => .putA v (.inl q)
  | .getA j => .getA (fun v => .inl (j v))
  | .putB v q => .putB v (.inl q)
  | .getB j => .getB (fun v => .inl (j v))

/-- 地址 j 表示首个 1 已消费，高前缀还剩 j 位，后端继续读取其余随机位。 -/
def table (d : ℕ) (L : V → Cmd V) (q : ℕ → V) : State d V → Cmd (State d V)
  | .inl s => lift (L s)
  | .inr i =>
    if i.val = 0 then .halt false
    else .toss fun v => if v then .inl (q (i.val-1)) else .inr ⟨i.val-1,by omega⟩

def tree (T : ℕ → Tree) : ℕ → Tree
  | 0 => .halt false
  | j+1 => .fork (tree T j) (T j)

variable {L : V → Cmd V} {q : ℕ → V} {s : V} {x y z : Bits} {t : Tree} {T : ℕ → Tree}

theorem lifted (h : Runs L s x y z t) : Runs (table d L q) (.inl s) x y z t := by
  induction h with
  | halt h => exact .halt (by rw [table,h]; rfl)
  | read h _ ih => exact .read (by rw [table,h]; rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [table,h]; rfl) ih il
  | putA h _ ih => exact .putA (by rw [table,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h]; rfl) ih

theorem runs {j : ℕ} (hj : j ≤ d)
    (h : ∀ i < j, Runs L (q i) x y z (T i)) :
    Runs (table d L q) (.inr ⟨j,by omega⟩) x y z (tree T j) := by
  induction j with
  | zero => exact .halt rfl
  | succ j ih =>
    exact .toss rfl (ih (by omega) (fun i hi => h i (by omega))) (lifted (h j (by omega)))

theorem reject (T : ℕ → Tree) (d : ℕ) (c : Bits) :
    (tree T d).time (List.replicate d false ++ c) = d+1 ∧
    (tree T d).accept (List.replicate d false ++ c) = false := by
  induction d with
  | zero => simp [tree,Tree.time,Tree.accept]
  | succ d ih => simp [tree,List.replicate_succ,Tree.time,Tree.accept,ih.1,ih.2]

theorem live (T : ℕ → Tree) (d j : ℕ) (c : Bits) :
    (tree T (d+j+1)).time (List.replicate d false ++ true::c) = (T j).time c + d+1 ∧
    (tree T (d+j+1)).accept (List.replicate d false ++ true::c) = (T j).accept c := by
  induction d with
  | zero => simp [tree,Tree.time,Tree.accept]
  | succ d ih =>
    rw [Nat.succ_add]
    simp [tree,List.replicate_succ,Tree.time,Tree.accept] at ih ⊢
    exact ih

theorem credit (R D : ℚ) (h : ∀ j < d, (T j).credit R ≥ D) :
    (tree T d).credit R ≥ D - 4 + (3-D)/2^d := by
  induction d with
  | zero => simp [tree,Tree.credit]; linarith
  | succ d ih =>
    rw [tree,Tree.credit,pow_succ,div_mul_eq_div_div]
    linarith [h d (by omega),ih (fun j hj => h j (by omega))]

variable {K : ℕ} [NeZero K] {W : Screen.Filter A}

/-- 初次进后端时九轨帧尚未动过。每一个分支都要证明实际继续执行的程序。 -/
structure Live (d K : ℕ) (W : Screen.Filter A) (V : Type) where
  L : V → Cmd V
  q : ℕ → V
  T : ℕ → ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → hit n = false → ∀ j < d,
    Runs L (q j) [] (Radix.Pre.packet (Radix.height K n.size) n (factor n)
      ((n-1)/factor n)) [] (T n j)

def backend (P : Live d K W V) : Backend K W (State d V) where
  L := table d P.L P.q
  q := .inr ⟨d,by omega⟩
  tree n := tree (P.T n) d
  runs n ho hb hh := runs le_rfl (P.runs n ho hb hh)

variable [Fintype V] {k : ℕ} (P : Live d K W V)
  (e : Addr (Core K A (State d V) ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem cut (ho : n%2 = 1) (hb : blocked W n = false) (hh : hit n = false)
    (hs : 24*d ≤ n.size) (ha : a = 1+i) (hc : a^3 ≤ n+1) (c : Bits) :
    let z := high d (width n.size) i ++ c
    ((plan (backend P)).plan.machine e).ans n z = (false,[]) ∧
    ((plan (backend P)).plan.machine e).v n z = setup K n + work K n + d + 3 := by
  dsimp only
  rw [tiny hs ha hc,accept (backend P) e ho,clock (backend P) e ho,hb,hh]
  simp only [backend,Bool.or_self,Bool.false_eq_true,↓reduceIte,(reject _ _ _).1,(reject _ _ _).2]
  exact ⟨trivial,by omega⟩

theorem fast (ho : n%2 = 1) (hb : blocked W n = false) (hh : hit n = false)
    (hK : 13764 ≤ K) (hl : 2*K ≤ n.size) (hs : 24*d ≤ n.size)
    (ha : a = 1+i) (hc : a^3 ≤ n+1) (c : Bits) :
    ((plan (backend P)).plan.machine e).v n (high d (width n.size) i ++ c) < CM.V n.size := by
  rw [(cut P e ho hb hh hs ha hc c).2]
  have h := (Radix.bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : 12*(setup K n+d+3) ≤ 7*n.size^2 := by
    have h₁ : setup K n + d + 3 ≤ 57*n.size := by unfold setup Radix.height; omega
    nlinarith [show 27528 ≤ n.size by omega]
  have := Radix.Pre.budget hK hl n (factor n) ht
  unfold work
  omega

/-- 丢弃的完整字数恰为原来的 2⁻ᵈ。重排字的方向后仍要证明存活分支的收益。 -/
theorem lost (hd : d ≤ w) :
    (Finset.range (2^w) |>.filter (fun j => high d w j = List.replicate d false)).card =
      2^(w-d) := by
  have he : (Finset.range (2^w) |>.filter (fun j => high d w j = List.replicate d false)) =
      Finset.range (2^(w-d)) := by
    ext j
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    constructor
    · rintro ⟨hj,h⟩
      exact (small hd hj).mp h
    · intro hj
      have hw := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le w d))
      exact ⟨hw,(small hd hw).mpr hj⟩
  rw [he,Finset.card_range]

/-- 走满开方的同一输入和同一短字改用高位在先时，任意后缀都会在主幂前拒绝。 -/
theorem rescued {m : ℕ} [NeZero m] (P : Live d K (guard m) V)
    (e : Addr (Core K (Screen.Reg m × Sparse.Phase) (State d V) ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (hK : 13764 ≤ K) (b : ℕ) :
    ∃ n a i : ℕ, b < n.size ∧ ¬ n.Prime ∧ i < 2^width n.size ∧ a = 1+i ∧
      a^(n-1)%n = 1 ∧ orderOf (a : ZMod n) = 12 ∧
      ∀ c : Bits, let z := high d (width n.size) i ++ c
        ((plan (backend P)).plan.machine e).ans n z = (false,[]) ∧
        ((plan (backend P)).plan.machine e).v n z = setup K n + longest K n.size + d + 3 ∧
        ((plan (backend P)).plan.machine e).v n z < CM.V n.size := by
  obtain ⟨a,n,hl,ha,hn,ho,hp,hb,hh,hc,⟨i,hi,he⟩,hu,hr,_⟩ :=
    together m (b+2*K+24*d)
  have hs : a^3 ≤ n+1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 3 ≤ 4)
    have := (big ha).1
    omega
  refine ⟨n,a,i,by omega,hp,hi,he,hu,hr,fun c => ?_⟩
  have ht := cut P e ho hb hh (by omega) he hs c
  exact ⟨ht.1,by rw [← hc]; exact ht.2,fast P e ho hb hh hK (by omega) (by omega) he hs c⟩

end
end BitRace.Replay.Composite.ShortWord.Prefix

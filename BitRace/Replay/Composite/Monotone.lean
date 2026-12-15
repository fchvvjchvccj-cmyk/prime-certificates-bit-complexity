import BitRace.Replay.Composite.Prefix

/-! 高位起读，见到 10 才进入后端。只在短字的前 d 位检查这一条件。 -/
namespace BitRace.Replay.Composite.ShortWord.Monotone

open BitRace.Replay.Composite.Dyadic
noncomputable section

variable {d i w j n a : ℕ} {A V : Type}

def ones (T : ℕ → Tree) : ℕ → Tree
  | 0 => .halt false
  | i+1 => .fork (T i) (ones T i)

def tree (T : ℕ → ℕ → Tree) (d : ℕ) := Prefix.tree (fun j => ones (T j) j) d

abbrev Inner (d : ℕ) (V : Type) := V ⊕ (Fin (d+1) × Fin (d+1))
abbrev State (d : ℕ) (V : Type) := Prefix.State d (Inner d V)

def lift : Cmd V → Cmd (Inner d V)
  | .halt ok => .halt ok
  | .read j => .read (fun v => .inl (j v))
  | .toss j => .toss (fun v => .inl (j v))
  | .putA v q => .putA v (.inl q)
  | .getA j => .getA (fun v => .inl (j v))
  | .putB v q => .putB v (.inl q)
  | .getB j => .getB (fun v => .inl (j v))

def table (d : ℕ) (L : V → Cmd V) (q : ℕ → ℕ → V) : Inner d V → Cmd (Inner d V)
  | .inl s => lift (L s)
  | .inr (j,i) =>
    if i.val = 0 then .halt false
    else .toss fun b => if b then .inr (j,⟨i.val-1,by omega⟩) else .inl (q j.val (i.val-1))

variable {L : V → Cmd V} {q : ℕ → ℕ → V} {s : V} {x y z : Bits}
    {t : Tree} {T : ℕ → ℕ → Tree}

theorem lifted (h : Runs L s x y z t) : Runs (table d L q) (.inl s) x y z t := by
  induction h with
  | halt h => exact .halt (by rw [table,h]; rfl)
  | read h _ ih => exact .read (by rw [table,h]; rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [table,h]; rfl) ih il
  | putA h _ ih => exact .putA (by rw [table,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h]; rfl) ih

theorem runs (hj : j ≤ d) (hi : i ≤ j)
    (h : ∀ r < i, Runs L (q j r) x y z (T j r)) :
    Runs (table d L q) (.inr (⟨j,by omega⟩,⟨i,by omega⟩)) x y z (ones (T j) i) := by
  induction i with
  | zero => exact .halt rfl
  | succ i ih =>
    exact .toss rfl (lifted (h i (by omega))) (ih (by omega) (fun r hr => h r (by omega)))

def start (d j : ℕ) : Inner d V :=
  let i : Fin (d+1) := ⟨min j d,by omega⟩
  .inr (i,i)

/-- j 为首次 1 后剩余的前缀位数，i 为首次 10 后剩余的前缀位数。
    后端可以据此恢复已读的零串、连续的 1和最后一个零。 -/
structure Live (d K : ℕ) (W : Screen.Filter A) (V : Type) where
  L : V → Cmd V
  q : ℕ → ℕ → V
  T : ℕ → ℕ → ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → hit n = false → ∀ j < d, ∀ i < j,
    Runs L (q j i) [] (Radix.Pre.packet (Radix.height K n.size) n (factor n)
      ((n-1)/factor n)) [] (T n j i)

def backend {K : ℕ} {W : Screen.Filter A} (P : Live d K W V) : Backend K W (State d V) where
  L := Prefix.table d (table d P.L P.q) (start d)
  q := .inr ⟨d,by omega⟩
  tree n := tree (P.T n) d
  runs n ho hb hh := by
    apply Prefix.runs le_rfl
    intro j hj
    simp only [start,min_eq_left hj.le]
    exact runs hj.le le_rfl (P.runs n ho hb hh j hj)

theorem ones_reject (T : ℕ → Tree) (i : ℕ) (c : Bits) :
    (ones T i).time (List.replicate i true ++ c) = i+1 ∧
    (ones T i).accept (List.replicate i true ++ c) = false := by
  induction i with
  | zero => simp [ones,Tree.time,Tree.accept]
  | succ i ih => simp [ones,List.replicate_succ,Tree.time,Tree.accept,ih.1,ih.2]

def banned (z : Bits) := ∃ l r : ℕ, z = List.replicate l false ++ List.replicate r true

theorem reject (T : ℕ → ℕ → Tree) (hb : banned z) (c : Bits) :
    (tree T z.length).time (z ++ c) = z.length+1 ∧
    (tree T z.length).accept (z ++ c) = false := by
  obtain ⟨l,_|r,rfl⟩ := hb
  · simp only [List.replicate_zero,List.append_nil,List.length_replicate,tree]
    exact Prefix.reject _ _ _
  · simp only [List.length_append,List.length_replicate,List.replicate_succ,
      List.append_assoc,List.cons_append,tree,List.length_cons,← Nat.add_assoc]
    have h := Prefix.live (fun j => ones (T j) j) l r (List.replicate r true ++ c)
    rw [h.1,h.2,(ones_reject _ _ _).1,(ones_reject _ _ _).2]
    exact ⟨by omega,rfl⟩

theorem length (d w i : ℕ) : (Prefix.high d w i).length = d := by
  induction d generalizing w i with
  | zero => rfl
  | succ d ih => rw [Prefix.high,List.length_cons,ih]

theorem top (hd : d ≤ w) :
    Prefix.high d w (2^w-1) = List.replicate d true := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    have ht : 0 < 2^(w-1) := by positivity
    have hw : 2^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have hm : (2^w-1)%2^(w-1) = 2^(w-1)-1 := by
      rw [show 2^w-1 = (2^(w-1)-1)+2^(w-1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [Prefix.high,List.replicate_succ,hm,ih (by omega),decide_eq_true (by omega : 2^(w-1) ≤ 2^w-1)]

theorem power (hd : d ≤ w) (hj : j ≤ w) : banned (Prefix.high d w (2^j-1)) := by
  induction d generalizing w with
  | zero => exact ⟨0,0,rfl⟩
  | succ d ih =>
    rcases hj.eq_or_lt with h|h
    · rw [h,top hd]; exact ⟨0,d+1,rfl⟩
    have hl : 2^j-1 < 2^(w-1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ w-1 by omega)
      have : 0 < 2^j := by positivity
      omega
    obtain ⟨l,r,hr⟩ := ih (by omega : d ≤ w-1) (by omega)
    exact ⟨l+1,r,by rw [Prefix.high,decide_eq_false hl.not_ge,Nat.mod_eq_of_lt hl,
      hr,List.replicate_succ,List.cons_append]⟩

theorem guarded (hs : 24*d ≤ n.size) (ha : a = 1+i) (hi : i < 2^width n.size)
    (hc : a^3 ≤ n+1 ∨ ∃ j : ℕ, a = 2^j) : banned (Prefix.high d (width n.size) i) := by
  rcases hc with h|⟨r,h⟩
  · rw [Prefix.tiny hs ha h]
    exact ⟨d,0,by simp⟩
  have hr : r ≤ width n.size := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  rw [show i = 2^r-1 by omega]
  exact power (by unfold width; omega) hr

variable {K k : ℕ} [NeZero K] {W : Screen.Filter A} [Fintype V]
  (P : Live d K W V)
  (e : Addr (Core K A (State d V) ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem fast (ho : n%2 = 1) (hb : blocked W n = false) (hh : hit n = false)
    (hK : 13764 ≤ K) (hl : 2*K ≤ n.size) (hs : 24*d ≤ n.size)
    (ha : a = 1+i) (hi : i < 2^width n.size)
    (hc : a^3 ≤ n+1 ∨ ∃ j : ℕ, a = 2^j) (c : Bits) :
    let z := Prefix.high d (width n.size) i ++ c
    ((plan (backend P)).plan.machine e).ans n z = (false,[]) ∧
    ((plan (backend P)).plan.machine e).v n z = setup K n + work K n + d + 3 ∧
    ((plan (backend P)).plan.machine e).v n z < CM.V n.size := by
  have hr := reject (P.T n) (guarded hs ha hi hc) c
  rw [length] at hr
  dsimp only
  rw [accept (backend P) e ho,clock (backend P) e ho,hb,hh]
  simp only [backend,Bool.or_self,Bool.false_eq_true,↓reduceIte,hr.1,hr.2]
  refine ⟨trivial,by omega,?_⟩
  have h := (Radix.bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : 12*(setup K n+d+3) ≤ 7*n.size^2 := by
    have h₁ : setup K n + d + 3 ≤ 57*n.size := by unfold setup Radix.height; omega
    nlinarith [show 27528 ≤ n.size by omega]
  have := Radix.Pre.budget hK hl n (factor n) ht
  unfold work
  omega

end
end BitRace.Replay.Composite.ShortWord.Monotone

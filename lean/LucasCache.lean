import LucasBridge

/-! 固定数量的低位列驻留在控制器中。整段只借用一次前缀，末尾恢复。
    其余高位仍由双栈指令逐位搬运，所有控制位照读。 -/

namespace BitRace.EF.Criterion.LucasCache

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge

variable {w H K N : ℕ} {Q S : Type} {a b u : Bits} {tree : Tree}

private theorem cat (g : Rule Q w) (q : Q) (l r : List (Column w)) :
    walk g q (l ++ r) =
      let x := walk g q l
      let y := walk g x.1 r
      (y.1,x.2 ++ y.2) := by
  induction l generalizing q with
  | nil => simp [walk]
  | cons c l ih => simp [walk,ih]

private theorem revcat (l r : List (Column w)) :
    Sweep.flip (l ++ r) = Sweep.flip r ++ Sweep.flip l := by
  simp [Sweep.flip]

/-- 将一次完整往返分解成有限表、剩余列往返和有限表。 -/
theorem split (g : Bool → Rule Q w) (q : Q) (l r : List (Column w)) :
    both g q (l ++ r) =
      let x := walk (g false) q l
      let y := both g x.1 r
      let z := walk (g true) y.1 (Sweep.flip x.2)
      (z.1,Sweep.flip z.2 ++ y.2) := by
  simp only [both,cat,revcat]

abbrev Bank (w H : ℕ) := {l : List (Column w) // l.length ≤ H}

noncomputable instance (w H : ℕ) : Fintype (Bank w H) :=
  (List.finite_length_le (Column w) H).fintype

def keep (H : ℕ) (l : List (Column w)) : Bank w H :=
  ⟨l.take H,by simp⟩

/-- 按固定列宽拆开已读取的位串。截断和非法标记走缺省分支。 -/
def unpack (w : ℕ) : ℕ → Bits → List (Column w)
  | 0, _ => []
  | h+1, true::l =>
    if hl : w ≤ l.length then
      ⟨l.take w,by simp [hl]⟩ :: unpack w h (l.drop w)
    else []
  | _+1, _ => []

theorem decode (l : List (Column w)) (hl : l.length ≤ H) :
    unpack w H (layout l) = l := by
  induction l generalizing H with
  | nil => cases H <;> rfl
  | cons c l ih =>
    cases H with
    | zero => simp at hl
    | succ h =>
      have ht : w ≤ (c.val ++ layout l).length := by simp [c.property]
      rw [layout,unpack,dite_eq_left ht]
      have he : (c.val ++ layout l).drop w = layout l := by
        simpa only [c.property] using (List.drop_left (l₁ := c.val) (l₂ := layout l))
      rw [he,ih (by simpa using hl)]
      congr 1
      apply Subtype.ext
      simpa only [c.property] using (List.take_left (l₁ := c.val) (l₂ := layout l))

/-- 允许长度不超过 H 的驻留槽，仅满槽就至少有这么多种取值。
    这是控制类型的大小，未主张每个槽值都在合法运算中可达。 -/
theorem bank_size (w H : ℕ) : 2^(w*H) ≤ Fintype.card (Bank w H) := by
  let f : (Fin H → Column w) → Bank w H := fun v =>
    let c := (Equiv.vectorEquivFin (Column w) H).symm v
    ⟨c.val,c.property.le⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply (Equiv.vectorEquivFin (Column w) H).symm.injective
    exact Subtype.ext (congrArg (fun z : Bank w H => z.val) eq)
  have card : Fintype.card (Column w) = Fintype.card (Fin w → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool w)
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fun,card,Fintype.card_bool,Fintype.card_fin,pow_mul] using h

def span (K H : ℕ) := (bits K+1)*H

abbrev Slot (K H : ℕ) := Bank (bits K) H
abbrev Place (K H : ℕ) (S : Type) :=
  ((Buffer (span K H) ⊕ (Bool × Buffer (span K H))) ⊕
    (Slot K H × (Option (Core K) ⊕ (Mode × Node K)))) ⊕ S

def emit (K H : ℕ) (out : S) : Bits → Place K H S
  | [] => .inr out
  | x::xs => if h : xs.length ≤ span K H then .inl (.inl (.inr (x,⟨xs,h⟩))) else .inr out

/-- 所有内部分支都持有前缀，只有跳往外部后继才恢复真实栈。 -/
def route (d : Codec K) (c : Slot K H) : Addr K S → Place K H S
  | .inr out => emit K H out (layout c.val).reverse
  | .inl (.inl p) => .inl (.inr (c,.inl p))
  | .inl (.inr (m,.enter false q)) =>
    let y := walk (LucasBridge.engine d m false) q c.val
    .inl (.inr (keep H y.2,.inr (m,.enter false y.1)))
  | .inl (.inr (m,s)) => .inl (.inr (c,.inr (m,s)))

def link (d : Codec K) (out : S) (m : Mode) (c : Slot K H) :
    Node K → Place K H S
  | .done q =>
    let z := walk (LucasBridge.engine d m true) q (Sweep.flip c.val)
    route d (keep H (Sweep.flip z.2)) (LucasBridge.wire out m (.done z.1))
  | s => .inl (.inr (c,.inr (m,s)))

def load (d : Codec K) (H : ℕ) (S : Type) (l : Bits) : Place K H S :=
  if h : l.length < span K H then .inl (.inl (.inl ⟨l,h.le⟩))
  else route d (keep H (unpack (bits K) H l)) (start K S)

def program (d : Codec K) (H : ℕ) (out : S)
    (next : S → Cmd (Place K H S)) : Place K H S → Cmd (Place K H S)
  | .inl (.inl (.inl l)) => .getA (fun o => load d H S (l.val ++ [o.getD false]))
  | .inl (.inl (.inr (x,r))) => .putA x (emit K H out r.val)
  | .inl (.inr (c,.inl p)) => .getB (fun o => route d c (branch out p o))
  | .inl (.inr (c,.inr (m,s))) =>
    command (LucasBridge.engine d m) (link d out m c) s
  | .inr s => next s

variable {d : Codec K} {out : S} {P : Place K H S → Cmd (Place K H S)}

structure Wired (P : Place K H S → Cmd (Place K H S)) (d : Codec K) (out : S) : Prop where
  loadA : ∀ l, P (.inl (.inl (.inl l))) = .getA (fun o => load d H S (l.val ++ [o.getD false]))
  saveA : ∀ x r, P (.inl (.inl (.inr (x,r)))) = .putA x (emit K H out r.val)
  gateB : ∀ c p, P (.inl (.inr (c,.inl p))) = .getB (fun o => route d c (branch out p o))
  inside : ∀ m c, Connected P (LucasBridge.engine d m) (link d out m c)

theorem wired (d : Codec K) (H : ℕ) (out : S) (next : S → Cmd (Place K H S)) :
    Wired (program d H out next) d out := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro m c s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl


private theorem feed (h : Wired P d out) (l r : Bits) (hl : (l++r).length = span K H)
    (hr : Runs P (load d H S (l++r)) u a b tree) :
    Runs P (load d H S l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using hr
  | cons c r ih =>
    have hm : l.length < span K H := by simp at hl; omega
    rw [load,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.getA (h.loadA _)
    exact ih (l++[c]) (by simpa using hl) (by simpa using hr)

private theorem drain (h : Wired P d out) (r : Bits) (hr : r.length ≤ span K H)
    (rest : Runs P (.inr out) u (r.reverse++a) b tree) :
    Runs P (emit K H out r) u a b (timed r.length tree) := by
  induction r generalizing a with
  | nil => simpa [emit,timed] using rest
  | cons c r ih =>
    have hm : r.length ≤ span K H := by simp at hr; omega
    rw [emit,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.putA (h.saveA _ _)
    apply ih hm
    simpa using rest

def holds (P : Place K H S → Cmd (Place K H S)) (d : Codec K) (u a : Bits)
    (s : Addr K S) (l : List (Col K)) (b : Bits) (t : Tree) :=
  Runs P (route d (keep H l) s) u (stack (l.drop H) a) b t

private theorem step (h : Wired P d out) (m : Mode) (q : LucasPair.State K × Look K)
    (l r : List (Col K)) (hl : l.length = H)
    (rest : let w := both (LucasBridge.engine d m) q (l++r)
            holds P d u a (LucasBridge.wire out m (.done w.1)) w.2 b tree) :
    holds P d u a (.inl (.inr (m,.enter false q))) (l++r) b
      (timed (cost (bits K) r.length) tree) := by
  let g := LucasBridge.engine d m
  let x := walk (g false) q l
  let y := both g x.1 r
  let z := walk (g true) y.1 (Sweep.flip x.2)
  have hx : x.2.length = H := (length_walk _ _ _).trans hl
  have hz : (Sweep.flip z.2).length = H := by
    rw [flip_length]
    exact (length_walk _ _ _).trans ((flip_length _).trans hx)
  have cut (p v : List (Col K)) (hp : p.length = H) :
      (keep H (p++v)).val = p ∧ (p++v).drop H = v := by
    simp only [keep,← hp,List.take_left,List.drop_left,and_self]
  have hk : keep H (Sweep.flip z.2 ++ y.2) = keep H (Sweep.flip z.2) := by
    apply Subtype.ext
    rw [(cut _ _ hz).1]
    exact (List.take_of_length_le hz.le).symm
  rw [LucasCache.split] at rest
  change holds P d u a (LucasBridge.wire out m (.done z.1)) (Sweep.flip z.2 ++ y.2) b tree at rest
  rw [holds,hk,(cut _ _ hz).2] at rest
  rw [holds,route,(cut l r hl).1,(cut l r hl).2]
  apply both_runs (h.inside m (keep H x.2)) r (q := x.1)
  rw [link,show (keep H x.2).val = x.2 from List.take_of_length_le hx.le]
  exact rest

def executor (h : Wired P d out) (u a : Bits) (N : ℕ) (hh : H ≤ N) : Executor d out N (N-H) where
  holds := holds P d u a
  read p l b t hr := Runs.getB (h.gateB _ p) hr
  round m s l b t hl hr := by
    have hp : (l.take H).length = H := by simp [hl,hh]
    have eq : (l.drop H).length = N-H := by simp [hl]
    rw [← List.take_append_drop H l,← eq]
    apply step h m (s,(none,none)) (l.take H) (l.drop H) hp
    rw [List.take_append_drop,LucasBridge.engine,LucasWatch.attached]
    exact hr

theorem size (d : Codec K) (N x n : ℕ) : (ready d N x n).length = N := by
  induction N generalizing x n <;> simp_all [ready]

theorem frame (l : List (Col K)) (hh : H ≤ l.length) :
    (layout (keep H l).val).length = span K H ∧
    stack l a = layout (keep H l).val ++ stack (l.drop H) a := by
  constructor
  · simp [layout_length,keep,span,hh]
  · simp only [keep,stack,← List.append_assoc,← layout_append,List.take_append_drop]

def total (K H N L : ℕ) :=
  span K H + (trips (L*N)*cost (bits K) (N-H) + L + span K H)

/-- 真实双栈入口。装载和恢复各计一次，跨平方时低位不落栈。 -/
theorem batch {x n v extra : ℕ} (h : Wired P d out) (hh : H ≤ N)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P (.inr out) u (stack (ready d N z n) a) b tree) :
    Runs P (load d H S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasCache.total K H N (extra+1)) tree) := by
  have post (z : ℕ) (hz : z < 2*n) (he : z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n]) :
      holds P d u a (.inr out) (ready d N z n) b (timed (span K H) tree) := by
    obtain ⟨hs,hf⟩ := frame (a := a) (ready d N z n) (H := H) (by rwa [size])
    rw [holds,route,← hs,← List.length_reverse]
    apply drain h _ (by rw [List.length_reverse,hs])
    rw [List.reverse_reverse,← hf]
    exact r z hz he
  have run := execute (executor h u a N hh) hN ho hR hx hv post
  obtain ⟨hs,hf⟩ := frame (a := a) (ready d N x n) (H := H) (by rwa [size])
  rw [LucasCache.total,hf,timed_add,timed_add]
  conv => rhs; arg 1; rw [← hs]
  apply feed h [] _ (by simpa using hs)
  rw [List.nil_append,load,dite_eq_right (by omega),decode _ (keep H _).property]
  have hk (l : List (Col K)) : keep H (keep H l).val = keep H l :=
    Subtype.ext (List.take_of_length_le (keep H l).property)
  rw [hk]
  exact run


theorem total_eq (K H N L : ℕ) :
    LucasCache.total K H N L =
      2*((3*K+2)*H) + ((L*N+1)/2)*((12*K+8)*(N-H)+4) + L := by
  unfold LucasCache.total span bits cost trips
  ring

theorem saved (K H N L : ℕ) (hh : H ≤ N) (hn : 1 < N) (hl : 0 < L) :
    LucasBridge.total K N L =
      LucasCache.total K H N L + (4*trips (L*N)-2)*span K H := by
  have hv : 2 ≤ 4*trips (L*N) := by
    have := Nat.le_mul_of_pos_left N hl
    unfold trips
    omega
  have hd : cost (bits K) N = cost (bits K) (N-H) + 4*span K H := by
    unfold cost span
    rw [← Nat.mul_assoc,add_right_comm (_ * (N-H)),← Nat.mul_add,Nat.sub_add_cancel hh]
  unfold LucasBridge.total LucasCache.total
  have eq := Nat.sub_add_cancel hv
  have hm := congrArg (fun a => a*span K H) eq
  rw [hd]
  linarith only [hm]

/-- 逐段计费，每个段都单独收取装入和还原。 -/
theorem segments_eq (K H N : ℕ) (ls : List ℕ) :
    2*(ls.map (LucasCache.total K H N)).sum =
      (ls.sum*N + padding N ls)*cost (bits K) (N-H) + 2*ls.sum +
        4*ls.length*span K H := by
  have one (l : ℕ) : 2*trips (l*N) = l*N + l*N%2 := by unfold trips; omega
  induction ls with
  | nil => simp [padding]
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,mul_add,ih,List.sum_cons,List.length_cons,
      show padding N (l::ls) = l*N%2 + padding N ls by rfl,LucasCache.total]
    have eq := congrArg (fun a => a*cost (bits K) (N-H)) (one l)
    linarith only [eq]

theorem octant_16384 (L : ℕ) :
    (LucasCache.total 16384 1 9 L ≤ 131072^2/2 ↔ L ≤ 1213) ∧
    (LucasCache.total 16384 1 9 L ≤ 11*131072^2/20 ↔ L ≤ 1334) ∧
    (166318246 + LucasCache.total 16384 1 9 L + 9 ≤ 11453802336 + 49153 ↔ L ≤ 1594) ∧
    (902*LucasSweep.bill 16384 9 ≤ LucasCache.total 16384 1 9 L ↔ 2030 ≤ L) := by
  rw [total_eq]
  norm_num [LucasSweep.bill,cost,bits]
  omega

end BitRace.EF.Criterion.LucasCache

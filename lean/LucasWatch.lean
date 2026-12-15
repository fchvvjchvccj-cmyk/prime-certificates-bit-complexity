import LucasSweep

/-!
三轨平方末次回扫时识别蒙哥马利域中的正负一。
状态只依赖块宽。检查在回写前读取输出列，不改变帧、控制带或栈指令数。
-/

namespace BitRace.EF.Criterion.LucasWatch

open BitRace.Replay Sweep MulDigit LucasSweep

variable {K N x y n i : ℕ}

/-- 与 E0a 的最短整列布局一致。 -/
def columns (K n : ℕ) := (n.size+K+1)/K

theorem fit (hk : 0 < K) (hn : 0 < n) :
    0 < columns K n ∧ 4*n ≤ (2^K)^columns K n ∧ (2^K)^columns K n ≤ 4*2^K*n := by
  have hs := Nat.size_pos.mpr hn
  have hd := Nat.mod_add_div (n.size+K+1) K
  have hm := Nat.mod_lt (n.size+K+1) hk
  unfold columns
  rw [← pow_mul]
  refine ⟨(Nat.le_div_iff_mul_le hk).mpr (by omega),?_,?_⟩
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show n.size + 2 ≤ K*((n.size+K+1)/K) by omega)
    rw [pow_add] at h
    have := Nat.lt_size_self n
    omega
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show K*((n.size+K+1)/K) ≤ (n.size-1)+K+2 by omega)
    rw [pow_add,pow_add] at h
    have ht := Nat.lt_size.mp (show n.size-1 < n.size by omega)
    exact h.trans (by nlinarith only [Nat.mul_le_mul_right (2^K) ht])

/-- 负根判据为 R+z=c*n，正根判据为 R=c*n+z。 -/
def lhs (neg : Bool) (z : ℕ) := if neg then z else 0
def rhs (neg : Bool) (z : ℕ) := if neg then 0 else z

def cap (K : ℕ) := 4*2^K+2
abbrev Factor (K : ℕ) := Fin (cap K)
abbrev Debt (K : ℕ) := Fin (cap K+1)
abbrev Bank (K : ℕ) := Bool → Factor K → Option (Debt K)

def seed (K : ℕ) : Bank K := fun _ _ => some ⟨1,by unfold cap; omega⟩

/-- 每个候选商只留一个非负余量。越界后永久淘汰。 -/
def advance (z p : Digit K) (s : Bank K) : Bank K := fun neg c => do
  let a ← s neg c
  let u := 2^K*a.val + lhs neg z.val
  let v := c.val*p.val + rhs neg z.val
  if h : v ≤ u ∧ u-v < cap K+1 then some ⟨u-v,h.2⟩ else none

private theorem advance_iff (z p : Digit K) (s : Bank K) (neg : Bool)
    (c : Factor K) (h : Debt K) :
    advance z p s neg c = some h ↔ ∃ a, s neg c = some a ∧
      2^K*a.val + lhs neg z.val = c.val*p.val + rhs neg z.val + h.val := by
  unfold advance
  cases s neg c with
  | none => simp
  | some a =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    rw [show (∃ b, a = b ∧ 2^K*b.val + lhs neg z.val =
        c.val*p.val + rhs neg z.val + h.val) ↔ 2^K*a.val + lhs neg z.val =
        c.val*p.val + rhs neg z.val + h.val by simp]
    split
    · rw [Option.some.injEq,Fin.ext_iff]
      dsimp only
      omega
    · simp only [reduceCtorEq, false_iff]
      omega

private theorem link {A B : ℕ} (z p : Digit K) (neg : Bool) (c : Factor K) (h : Debt K) :
    (∃ a : Debt K, A = B+a.val ∧
      2^K*a.val + lhs neg z.val = c.val*p.val + rhs neg z.val + h.val) ↔
      2^K*A + lhs neg z.val = 2^K*B + (c.val*p.val + rhs neg z.val + h.val) := by
  constructor
  · rintro ⟨a,ha,he⟩
    rw [ha,mul_add,add_assoc,he]
  intro he
  have hz : lhs neg z.val < 2^K := by cases neg <;> simp [lhs,z.isLt]
  have hz' : rhs neg z.val < 2^K := by cases neg <;> simp [rhs,z.isLt]
  have hab : B ≤ A := by
    by_contra! hf
    have := Nat.mul_le_mul_left (2^K) (show A+1 ≤ B by omega)
    rw [mul_add,mul_one] at this
    omega
  have he' : 2^K*(A-B) + lhs neg z.val = c.val*p.val + rhs neg z.val + h.val := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^K) hab
    omega
  have hlt : A-B < cap K+1 := by
    have hc := Nat.mul_le_mul (show c.val ≤ cap K-1 by omega)
      (show p.val ≤ 2^K-1 by omega)
    have hk : 1 ≤ 2^K := by
      have : 0 < 2^K := by positivity
      omega
    have hb : 1 ≤ cap K := by unfold cap; omega
    apply Nat.lt_of_mul_lt_mul_left (a := 2^K)
    nlinarith only [he',hc,hz',h.isLt,Nat.zero_le (lhs neg z.val),
      congrArg (fun v => v*(2^K-1)) (Nat.sub_add_cancel hb),
      congrArg (fun v => cap K*v) (Nat.sub_add_cancel hk),hk]
  exact ⟨⟨A-B,hlt⟩,by dsimp; omega,he'⟩

def observe (d : Codec K) (col : Column (bits K)) (s : Bank K) :=
  let (z,p,_,_) := d.symm col
  advance z p s

theorem invariant (d : Codec K) (hn : n < (2^K)^N) (hy : y < (2^K)^N)
    (neg : Bool) (c : Factor K) (h : Debt K) :
    (ready d N y n).foldr (observe d) (seed K) neg c = some h ↔
      (2^K)^N + lhs neg y = c.val*n + rhs neg y + h.val := by
  induction N generalizing n y h with
  | zero =>
    simp only [pow_zero] at hn hy
    simp [ready,seed,Fin.ext_iff,show n = 0 by omega,show y = 0 by omega,lhs,rhs]
  | succ N ih =>
    have small (v : ℕ) (hv : v < (2^K)^(N+1)) : v/2^K < (2^K)^N :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    simp only [ready,List.foldr_cons,observe,Equiv.symm_apply_apply,advance_iff,
      ih (small n hn) (small y hy)]
    rw [link,pow_succ' (2^K)]
    have hn' : c.val*n = c.val*(n%2^K)+c.val*(2^K*(n/2^K)) := by
      rw [← mul_add,Nat.mod_add_div]
    rw [hn']
    cases neg <;> simp only [lhs,rhs,digit,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> intro he <;> linarith only [he,Nat.mod_add_div y (2^K)]

def hit (s : Bank K) (neg : Bool) : Bool :=
  decide (∃ c, s neg c = some (⟨0,by omega⟩ : Debt K))

def matchesSign (R n y : ℕ) (neg : Bool) : Prop :=
  if neg then R+y ≡ 0 [MOD n] else y ≡ R [MOD n]

theorem hit_iff (d : Codec K) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hy : y < 2*n) (neg : Bool) :
    hit ((ready d N y n).foldr (observe d) (seed K)) neg = true ↔
      matchesSign ((2^K)^N) n y neg := by
  have hn : n < (2^K)^N := by omega
  have hz : y < (2^K)^N := by omega
  have ht : (2^K)^N+y < cap K*n := by unfold cap; rw [add_mul]; omega
  simp only [hit,decide_eq_true_eq,invariant d hn hz,add_zero]
  cases neg with
  | false =>
    simp only [matchesSign,lhs,rhs,Bool.false_eq_true,ite_false,add_zero,
      Nat.modEq_iff_dvd' hz.le]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c.val,by rw [mul_comm n]; omega⟩
    · rintro ⟨c,hc⟩
      rw [mul_comm n] at hc
      exact ⟨⟨c,Nat.lt_of_mul_lt_mul_right (by omega : c*n < cap K*n)⟩,by dsimp; omega⟩
  | true =>
    simp only [matchesSign,lhs,rhs,ite_true,add_zero,Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c.val,by rw [mul_comm n]; exact hc⟩
    · rintro ⟨c,hc⟩
      rw [mul_comm n] at hc
      exact ⟨⟨c,Nat.lt_of_mul_lt_mul_right (by omega : c*n < cap K*n)⟩,hc⟩

theorem decode {v : ℕ} (ho : Odd n) (hy : y ≡ (2^K)^N*v [MOD n]) (neg : Bool) :
    matchesSign ((2^K)^N) n y neg ↔
      (if neg then v+1 ≡ 0 [MOD n] else v ≡ 1 [MOD n]) := by
  have hp := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  cases neg with
  | false =>
    simp only [matchesSign,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      apply Nat.ModEq.cancel_left_of_coprime hp.symm
      rw [mul_one]
      exact hy.symm.trans h
    · intro h
      exact hy.trans (by simpa using h.mul_left ((2^K)^N))
  | true =>
    simp only [matchesSign,ite_true]
    have he : (2^K)^N * (v+1) ≡ (2^K)^N+y [MOD n] := by
      rw [mul_add,mul_one,add_comm]
      exact hy.symm.add_left _
    constructor
    · intro h
      apply Nat.ModEq.cancel_left_of_coprime hp.symm
      rw [mul_zero]
      exact he.trans h
    · intro h
      exact he.symm.trans (by simpa using h.mul_left ((2^K)^N))

/-- 只缓存两列。第三列起，每个符号各存一个商和一个可失效的余量。 -/
inductive Small (K : ℕ) where
  | empty
  | first (z p : Digit K)
  | pair (z p w q : Digit K)
  | sparse (idx : Bool → Factor K) (value : Bool → Option (Debt K))
  deriving Fintype

def expand : Small K → Bank K
  | .empty => seed K
  | .first z p => advance z p (seed K)
  | .pair z p w q => advance z p (advance w q (seed K))
  | .sparse j v => fun neg c => if c = j neg then v neg else none

def index (K n y : ℕ) (neg : Bool) : Factor K :=
  ⟨(((2^K)^3 + lhs neg y - rhs neg y)/n) % cap K,Nat.mod_lt _ (by unfold cap; omega)⟩

def join (a b c : Digit K) := a.val + 2^K*(b.val+2^K*c.val)

def keep (idx : Bool → Factor K) (s : Bank K) : Small K :=
  .sparse idx (fun neg => s neg (idx neg))

def tick (z p : Digit K) : Small K → Small K
  | .empty => .first z p
  | .first w q => .pair z p w q
  | .pair w q t u =>
    keep (index K (join p q u) (join z w t)) (advance z p (expand (.pair w q t u)))
  | .sparse j v => keep j (advance z p (expand (.sparse j v)))

def watch (d : Codec K) (col : Column (bits K)) (s : Small K) : Small K :=
  let (z,p,_,_) := d.symm col
  tick z p s

private theorem keep_eq (j : Bool → Factor K) (s : Bank K)
    (h : ∀ neg c, c ≠ j neg → s neg c = none) :
    expand (keep j s) = s := by
  funext neg c
  simp only [keep,expand]
  split
  next he => rw [he]
  next he => exact (h neg c he).symm

private theorem join_digits (hy : y < (2^K)^3) :
    join (digit K y) (digit K (y/2^K)) (digit K (y/2^K/2^K)) = y := by
  have hs : y/2^K/2^K < 2^K := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ] using hy
  simp only [join,digit,Nat.mod_eq_of_lt hs,Nat.mod_add_div]

/-- 读完最高三列，任一存活的商必等于一次短除法的商。 -/
theorem unique_index (d : Codec K) (hk : 5 ≤ K) (hn : n < (2^K)^3)
    (hy : y < (2^K)^3) (hu : (2^K)^3 ≤ 4*2^K*(n+1))
    (neg : Bool) (c : Factor K) (h : Debt K)
    (hs : (ready d 3 y n).foldr (observe d) (seed K) neg c = some h) :
    c = index K n y neg := by
  have hp : 32 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hbig : cap K < n := by
    by_contra! he
    have hh := Nat.mul_le_mul_left (4*2^K) (show n+1 ≤ 4*2^K+3 by unfold cap at he; omega)
    have hh' : (2^K)^2 ≤ 4*(4*2^K+3) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^K by positivity)
      nlinarith only [hu,hh]
    nlinarith only [hp,hh']
  have hh := (invariant d hn hy neg c h).mp hs
  have he : (2^K)^3 + lhs neg y - rhs neg y = h.val + n*c.val := by
    rw [mul_comm n]
    omega
  apply Fin.ext
  simp only [index,he,Nat.add_mul_div_left _ _ (show 0 < n by omega),
    Nat.div_eq_of_lt (show h.val < n by omega),zero_add,Nat.mod_eq_of_lt c.isLt]

private theorem small_three (d : Codec K) (hn : n < (2^K)^3)
    (hy : y < (2^K)^3) :
    (ready d 3 y n).foldr (watch d) Small.empty =
      keep (index K n y) ((ready d 3 y n).foldr (observe d) (seed K)) := by
  simp only [ready,List.foldr_cons,List.foldr_nil,watch,observe,Equiv.symm_apply_apply,
    tick,expand,join_digits hn,join_digits hy]

theorem compact (d : Codec K) (hk : 5 ≤ K) (hn : n < (2^K)^N) (hy : y < (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*(n+1)) :
    expand ((ready d N y n).foldr (watch d) Small.empty) =
      (ready d N y n).foldr (observe d) (seed K) ∧
    (3 ≤ N → ∃ j v, (ready d N y n).foldr (watch d) Small.empty = Small.sparse j v) := by
  induction N generalizing n y with
  | zero => exact ⟨rfl,by omega⟩
  | succ N ih =>
    rcases lt_or_ge (N+1) 3 with hlt|hge
    · have : N = 0 ∨ N = 1 := by omega
      rcases this with rfl|rfl <;>
        simp [ready,watch,tick,expand,observe]
    rcases hge.eq_or_lt with he|hgt
    · rw [← he] at hn hy hu ⊢
      rw [small_three d hn hy]
      refine ⟨keep_eq _ _ ?_,fun _ => ⟨_,_,rfl⟩⟩
      intro neg c hc
      cases hh : (ready d 3 y n).foldr (observe d) (seed K) neg c with
      | none => rfl
      | some h => exact (hc (unique_index d hk hn hy hu neg c h hh)).elim
    have small (v : ℕ) (hv : v < (2^K)^(N+1)) : v/2^K < (2^K)^N :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    have hu' : (2^K)^N ≤ 4*2^K*(n/2^K+1) := by
      have hh : n+1 ≤ 2^K*(n/2^K+1) := by
        rw [mul_add,mul_one]
        have := Nat.mod_lt n (show 0 < 2^K by positivity)
        have := Nat.mod_add_div n (2^K)
        omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^K by positivity)
      rw [pow_succ' (2^K) N] at hu
      exact hu.trans ((Nat.mul_le_mul_left _ hh).trans (by apply le_of_eq; ring))
    obtain ⟨he,hs⟩ := ih (small n hn) (small y hy) hu'
    obtain ⟨j,v,hj⟩ := hs (by omega)
    simp only [ready,List.foldr_cons,watch,observe,Equiv.symm_apply_apply,← he,hj,tick]
    refine ⟨keep_eq _ _ ?_,fun _ => ⟨_,_,rfl⟩⟩
    intro neg c hc
    simp [advance,expand,hc]

/-- 通用输出观察器。去程只传递状态，回程只观察将要写出的列。 -/
def attach {Q A : Type} {w : ℕ} (g : Bool → Rule Q w) (f : Column w → A → A)
    (dir : Bool) : Rule (Q × A) w := fun q c =>
  let r := g dir q.1 c
  ((r.1, if dir then f (revCol r.2) q.2 else q.2),r.2)

theorem attached {Q A : Type} {w : ℕ} (g : Bool → Rule Q w) (f : Column w → A → A)
    (q : Q) (s : A) (cs : List (Column w)) :
    both (attach g f) (q,s) cs =
      let v := both g q cs
      ((v.1,v.2.foldr f s),v.2) := by
  have front (l : List (Column w)) (p : Q) :
      walk (attach g f false) (p,s) l =
        let r := walk (g false) p l
        ((r.1,s),r.2) := by
    induction l generalizing p with
    | nil => rfl
    | cons a l ih =>
      have h : attach g f false (p,s) a = (((g false p a).1,s),(g false p a).2) := rfl
      simp only [walk,h,ih]
  have rear (l : List (Column w)) (p : Q) (b : A) :
      walk (attach g f true) (p,b) l =
        let r := walk (g true) p l
        ((r.1,(Sweep.flip r.2).foldr f b),r.2) := by
    induction l generalizing p b with
    | nil => rfl
    | cons a l ih =>
      have h : attach g f true (p,b) a =
          (((g true p a).1,f (revCol (g true p a).2) b),(g true p a).2) := rfl
      simp only [walk,h,ih,Sweep.flip,List.map_cons,List.reverse_cons,List.foldr_append,
        List.foldr_cons,List.foldr_nil]
  simp only [both,front,rear]

/-- 最终命中时余量为零。 -/
theorem watch_correct (d : Codec K) (hk : 5 ≤ K) (hR : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hy : y < 2*n) (neg : Bool) :
    hit (expand ((ready d N y n).foldr (watch d) .empty)) neg = true ↔
      matchesSign ((2^K)^N) n y neg := by
  rw [(compact d hk (by omega : n < (2^K)^N) (by omega : y < (2^K)^N)
    (hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).1]
  exact hit_iff d hR hu hy neg

abbrev Place (K : ℕ) := PC (Mont.State K × Small K) (bits K)
def enter (q : Mont.State K) : Place K := .enter false (q,Small.empty)
def beginAt (K : ℕ) : Place K := enter (boot true 0)
abbrev Verdict := Bool → Bool

variable {S : Type} {P : S → Cmd S} {d : Codec K} {ι : Place K → S}
    {exit : Verdict → S} {u a b : Bits} {tree : Tree}

structure Wired (P : S → Cmd S) (d : Codec K) (ι : Place K → S) (exit : Verdict → S) :
    Prop where
  inside : Connected P (attach (step d) (watch d)) ι
  next : ∀ q s, ι (.done (q,s)) =
    if q.mark then exit (hit (expand s)) else ι (enter (boot false q.prior))

def wire (exit : Verdict → S) : Place K → Place K ⊕ S
  | .done (q,s) => if q.mark then .inr (exit (hit (expand s))) else .inl (enter (boot false q.prior))
  | p => .inl p

def moduleCode (d : Codec K) (exit : Verdict → S) (next : S → Cmd (Place K ⊕ S)) :
    Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl s => command (attach (step d) (watch d)) (wire exit) s
  | .inr s => next s

theorem module_wired (d : Codec K) (exit : Verdict → S) (next : S → Cmd (Place K ⊕ S)) :
    Wired (moduleCode d exit next) d (wire exit) (fun v => .inr (exit v)) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro p hp
  cases p with
  | done q => exact (hp q rfl).elim
  | _ => rfl


/-- 在原平方账单内产出两个判定位。索引 true 为负一，false 为正一。 -/
theorem square (h : Wired P d ι exit) (hk : 5 ≤ K) (hN : 0 < N)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n)
    (r : ∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*x [MOD n] →
      ∀ v : Verdict, (∀ neg, v neg = true ↔ matchesSign ((2^K)^N) n z neg) →
      Runs P (exit v) u (stack (ready d N z n) a) b tree) :
    Runs P (ι (beginAt K)) u (stack (ready d N x n) a) b (timed (LucasSweep.bill K N) tree) := by
  obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
  refine runTrajectory d hN (by omega) hR hx
    (fun q l t => Runs P (ι (enter q)) u (stack l a) b (timed t tree)) ?_
  intro q l t hl' w last more
  rw [timed_add,← hl']
  apply both_runs h.inside (q := (q,Small.empty))
  rw [attached,h.next]
  split
  next he =>
    obtain ⟨hw,ht⟩ := last he
    rw [hw,ht]
    exact r _ hl hc _ (watch_correct d hk hR hu hl)
  next he => exact more (Bool.eq_false_iff.mpr he)

/-- 只描述平方后的检查。起点的首次判断由调用者负责。 -/
def flags (n y : ℕ) : Verdict :=
  fun neg => if neg then decide (y+1 ≡ 0 [MOD n]) else decide (y ≡ 1 [MOD n])

def done (v : Verdict) := v true || v false

def used (n v : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if done (flags n (v^2)) then 1 else 1+used n (v^2) j

theorem used_le (n v j : ℕ) : 1 ≤ used n v j ∧ used n v j ≤ j+1 := by
  induction j generalizing v with
  | zero => simp [used]
  | succ j ih =>
    have := ih (v^2)
    rw [used]
    split <;> omega

def route (again : S) (out : Verdict → S) (v : Verdict) (flag : Option Bool) :=
  if done v then out v else if flag.getD false then again else out v

theorem liftSquare {v z : ℕ} (ho : Odd n)
    (hv : x ≡ (2^K)^N*v [MOD n]) (hz : (2^K)^N*z ≡ x*x [MOD n]) :
    z ≡ (2^K)^N*v^2 [MOD n] := by
  apply Nat.ModEq.cancel_left_of_coprime (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N).symm
  exact (hz.trans (hv.mul hv)).trans (by ring_nf; exact Nat.ModEq.refl _)

private theorem stepRun (ho : Odd n) (f : Verdict) (v z : ℕ) (hz : z ≡ (2^K)^N*v^2 [MOD n])
      (hf : ∀ neg, f neg = true ↔ matchesSign ((2^K)^N) n z neg) :
      f = flags n (v^2) := by
    funext neg
    apply Bool.eq_iff_iff.mpr
    rw [hf,decode ho hz]
    cases neg <;> simp [flags]

/-- 逐次检查的循环只依赖平方后的代表、判定位和实付费用。 -/
def Checked (P : S → Cmd S) (d : Codec K) (start : S) (exit : Verdict → S)
    (n N fee : ℕ) : Prop :=
  ∀ {x : ℕ} {u a b : Bits} {tree : Tree}, x < 2*n →
    (∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*x [MOD n] →
      ∀ f : Verdict, (∀ neg, f neg = true ↔ matchesSign ((2^K)^N) n z neg) →
      Runs P (exit f) u (stack (ready d N z n) a) b tree) →
    Runs P start u (stack (ready d N x n) a) b (timed fee tree)

/-- 连续平方直至出现正负一或段长用尽。提前结束时保留未消费的带尾。 -/
theorem untilSignOf {start : S} {fee : ℕ} {v extra : ℕ} {out : Verdict → S} (one : Checked P d start exit n N fee)
    (hg : ∀ f, P (exit f) = .getB (route start out f))
    (ho : Odd n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^used n v extra) [MOD n] →
      Runs P (out (flags n (v^(2^used n v extra)))) u (stack (ready d N z n) a)
        ((tape extra b).drop (used n v extra)) tree) :
    Runs P start u (stack (ready d N x n) a) (tape extra b)
      (timed (used n v extra * (fee+1)) tree) := by
  induction extra generalizing v x with
  | zero =>
    rw [used,one_mul,timed_add]
    apply one hx
    intro z hl hz f hf
    have hs := liftSquare ho hv hz
    rw [stepRun ho f v z hs hf,timed_succ]
    apply Runs.getB (hg _)
    have rr := r z hl (by simpa [used] using hs)
    simpa [used,tape,route,timed] using rr
  | succ j ih =>
    rw [used] at r ⊢
    by_cases he : done (flags n (v^2)) = true
    · rw [ite_eq_left he] at r ⊢
      rw [one_mul,timed_add]
      apply one hx
      intro z hl hz f hf
      have hs := liftSquare ho hv hz
      rw [stepRun ho f v z hs hf,timed_succ]
      apply Runs.getB (hg _)
      simpa [tape,route,he,timed,List.replicate_succ] using r z hl (by simpa using hs)
    · rw [ite_eq_right he] at r ⊢
      rw [show (1+used n (v^2) j)*(fee+1) =
        fee + (used n (v^2) j*(fee+1)+1) by ring,timed_add]
      apply one hx
      intro z hl hz f hf
      have hs := liftSquare ho hv hz
      rw [stepRun ho f v z hs hf,timed_succ]
      apply Runs.getB (hg _)
      simp only [route,he,tape,List.replicate_succ,List.cons_append,
        List.head?_cons,Option.getD_some,ite_true,List.tail_cons]
      apply ih hl hs
      rw [pow_add,pow_one,pow_mul] at r
      simpa [tape,List.replicate_succ,add_comm 1 (used n (v^2) j)] using r

theorem untilSign {v extra : ℕ} {out : Verdict → S} (h : Wired P d ι exit)
    (hg : ∀ f, P (exit f) = .getB (route (ι (beginAt K)) out f))
    (hk : 5 ≤ K) (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^used n v extra) [MOD n] →
      Runs P (out (flags n (v^(2^used n v extra)))) u (stack (ready d N z n) a)
        ((tape extra b).drop (used n v extra)) tree) :
    Runs P (ι (beginAt K)) u (stack (ready d N x n) a) (tape extra b)
      (timed (total K N (used n v extra)) tree) := by
  exact untilSignOf (fee := LucasSweep.bill K N) (d := d)
    (fun hx' r' => square h hk hN ho hR hu hx' r') hg ho hx hv r

/-- 实际的循环接线，一次 getB 同时处理段尾和正负一早退。 -/
abbrev Address (K : ℕ) (S : Type) := Place K ⊕ (Verdict ⊕ S)

def driver (d : Codec K) (out : Verdict → S) (next : S → Cmd (Address K S)) :
    Address K S → Cmd (Address K S) :=
  moduleCode d Sum.inl (fun p => match p with
    | .inl f => .getB (route (wire Sum.inl (beginAt K)) (fun v => .inr (.inr (out v))) f)
    | .inr s => next s)

theorem driver_wired (d : Codec K) (out : Verdict → S) (next : S → Cmd (Address K S)) :
    Wired (driver d out next) d (wire Sum.inl) (fun v => .inr (.inl v)) ∧
      ∀ f, driver d out next (.inr (.inl f)) =
        .getB (route (wire Sum.inl (beginAt K)) (fun v => .inr (.inr (out v))) f) := by
  refine ⟨?_,fun _ => rfl⟩
  unfold driver
  apply module_wired

/-- 若命中后还要清空控制带，在原出口保持判定位并读到终止符。 -/
def cleanRoute (again : S) (gate out : Verdict → S) (v : Verdict) (flag : Option Bool) :=
  if flag.getD false then (if done v then gate v else again) else out v

def cleanDriver (d : Codec K) (out : Verdict → S) (next : S → Cmd (Address K S)) :
    Address K S → Cmd (Address K S) :=
  moduleCode d Sum.inl (fun p => match p with
    | .inl f => .getB (cleanRoute (wire Sum.inl (beginAt K)) (fun v => .inr (.inl v))
        (fun v => .inr (.inr (out v))) f)
    | .inr s => next s)

theorem clean_wired (d : Codec K) (out : Verdict → S) (next : S → Cmd (Address K S)) :
    Wired (cleanDriver d out next) d (wire Sum.inl) (fun v => .inr (.inl v)) ∧
      ∀ f, cleanDriver d out next (.inr (.inl f)) =
        .getB (cleanRoute (wire Sum.inl (beginAt K)) (fun v => .inr (.inl v))
          (fun v => .inr (.inr (out v))) f) := by
  refine ⟨?_,fun _ => rfl⟩
  unfold cleanDriver
  apply module_wired

theorem drain {again : S} {out : Verdict → S} {f : Verdict}
    (hg : P (exit f) = .getB (cleanRoute again exit out f)) (hf : done f = true)
    (r : Runs P (out f) u a b tree) (extra : ℕ) :
    Runs P (exit f) u a (tape extra b) (timed (extra+1) tree) := by
  induction extra with
  | zero =>
    rw [timed_succ]
    exact .getB hg r
  | succ j ih =>
    rw [timed_succ]
    apply Runs.getB hg
    simpa [cleanRoute,tape,List.replicate_succ,hf] using ih

/-- 清带版精确账单。保留三轨结果和原来的两个栈底。 -/
theorem untilCleanOf {start : S} {fee : ℕ} {v extra : ℕ} {out : Verdict → S} (one : Checked P d start exit n N fee)
    (hg : ∀ f, P (exit f) = .getB (cleanRoute start exit out f))
    (ho : Odd n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^used n v extra) [MOD n] →
      Runs P (out (flags n (v^(2^used n v extra)))) u (stack (ready d N z n) a) b tree) :
    Runs P start u (stack (ready d N x n) a) (tape extra b)
      (timed (used n v extra * fee + (extra+1)) tree) := by
  induction extra generalizing v x with
  | zero =>
    rw [used,one_mul,timed_add]
    apply one hx
    intro z hl hz f hf
    have hs := liftSquare ho hv hz
    rw [stepRun ho f v z hs hf,timed_succ]
    apply Runs.getB (hg _)
    simpa [used,tape,cleanRoute,timed] using r z hl (by simpa [used] using hs)
  | succ j ih =>
    rw [used] at r ⊢
    by_cases he : done (flags n (v^2)) = true
    · rw [ite_eq_left he] at r ⊢
      rw [one_mul,timed_add]
      apply one hx
      intro z hl hz f hf
      have hs := liftSquare ho hv hz
      rw [stepRun ho f v z hs hf]
      apply drain (hg _) he
      simpa using r z hl (by simpa using hs)
    · rw [ite_eq_right he] at r ⊢
      rw [show (1+used n (v^2) j)*fee + (j+1+1) =
        fee + ((used n (v^2) j * fee + (j+1))+1) by ring,
        timed_add]
      apply one hx
      intro z hl hz f hf
      have hs := liftSquare ho hv hz
      rw [stepRun ho f v z hs hf,timed_succ]
      apply Runs.getB (hg _)
      simp only [cleanRoute,he,tape,List.replicate_succ,List.cons_append,
        List.head?_cons,Option.getD_some,ite_true,List.tail_cons]
      apply ih hl hs
      rw [pow_add,pow_one,pow_mul] at r
      exact r

theorem untilClean {v extra : ℕ} {out : Verdict → S} (h : Wired P d ι exit)
    (hg : ∀ f, P (exit f) = .getB (cleanRoute (ι (beginAt K)) exit out f))
    (hk : 5 ≤ K) (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^used n v extra) [MOD n] →
      Runs P (out (flags n (v^(2^used n v extra)))) u (stack (ready d N z n) a) b tree) :
    Runs P (ι (beginAt K)) u (stack (ready d N x n) a) (tape extra b)
      (timed (used n v extra * LucasSweep.bill K N + (extra+1)) tree) := by
  exact untilCleanOf (fee := LucasSweep.bill K N) (d := d)
    (fun hx' r' => square h hk hN ho hR hu hx' r') hg ho hx hv r

/-- 融合不会减去任何一次真实的全宽平方，适用于逐次收费的条件障碍。 -/
theorem floor_paid (K N j extra : ℕ) :
    j * LucasSweep.bill K N ≤ total K N j ∧
    j * LucasSweep.bill K N ≤ j * LucasSweep.bill K N + (extra+1) := by
  rw [total,mul_add]
  omega

def identityRule (K : ℕ) (_ : Bool) : Rule Unit (bits K) := fun q c => (q,c)

abbrev CheckPC (K : ℕ) := PC (Unit × Small K) (bits K)

def checkWire (exit : Verdict → S) : CheckPC K → CheckPC K ⊕ S
  | .done (_,s) => .inr (exit (hit (expand s)))
  | p => .inl p

def checkCode (d : Codec K) (exit : Verdict → S) (next : S → Cmd (CheckPC K ⊕ S)) :
    CheckPC K ⊕ S → Cmd (CheckPC K ⊕ S)
  | .inl p => command (attach (identityRule K) (watch d)) (checkWire exit) p
  | .inr s => next s

theorem check_connected (d : Codec K) (exit : Verdict → S) (next : S → Cmd (CheckPC K ⊕ S)) :
    Connected (checkCode d exit next) (attach (identityRule K) (watch d)) (checkWire exit) := by
  intro s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

/-- 若起点还没有判定位，可单独检查一次。此操作也是未融合对照组的额外费用。 -/
theorem inspectFrame {j : CheckPC K → S}
    (h : Connected P (attach (identityRule K) (watch d)) j)
    (hex : ∀ s, j (.done ((),s)) = exit (hit (expand s)))
    (hk : 5 ≤ K) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n) (hy : y < 2*n)
    (r : ∀ v : Verdict, (∀ neg, v neg = true ↔ matchesSign ((2^K)^N) n y neg) →
      Runs P (exit v) u (stack (ready d N y n) a) b tree) :
    Runs P (j (.enter false ((),.empty))) u (stack (ready d N y n) a) b
      (timed (cost (bits K) N) tree) := by
  have same (dir : Bool) (l : List (Column (bits K))) :
      walk (identityRule K dir) () l = ((),l) := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      have hp : identityRule K dir () c = ((),c) := rfl
      simp only [walk,hp,ih]
  have hl : (ready d N y n).length = N := by
    clear hR hu hy r
    induction N generalizing y n with
    | zero => rfl
    | succ N ih => simp [ready,ih]
  have hr := both_runs h (ready d N y n) (q := ((),Small.empty)) (a := a) (b := b)
    (tree := tree) (x := u)
  rw [hl] at hr
  apply hr
  rw [attached]
  simp only [both,same,Sweep.flip_flip,hex]
  exact r _ (watch_correct d hk hR hu hy)

/-- 对照为每次平方结束后再做一趟保持帧不变的独立往返检查。 -/
theorem saved (K N L : ℕ) :
    total K N L + L*cost (bits K) N = total K N L + L*((12*K+8)*N+4) := by
  unfold cost bits
  ring

end BitRace.EF.Criterion.LucasWatch

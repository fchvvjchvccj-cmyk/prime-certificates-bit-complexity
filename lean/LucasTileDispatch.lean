import LucasTileSingle

/-! 不预知列数。先原样往返一次并统计列数模三，整分用三列窗口，其余用窄列双轮。
两支交付同一缩放和同一后继。 -/
namespace BitRace.EF.Criterion.LucasTileDispatch
open BitRace.Replay Sweep LucasSweep LucasPair
open LucasBridge (Mode)
variable {K N n x v t : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

abbrev Place (K : ℕ) (S : Type) :=
  PC (Fin 3) (bits K) ⊕ Option (LucasTileSingle.Node K 3) ⊕ LucasBridge.Addr K S

def narrow (s : LucasBridge.Addr K S) : Place K S := .inr (.inr s)
def wide : LucasTileSingle.Place K 3 S → Place K S
  | none => .inr (.inl none)
  | some (.inl q) => .inr (.inl (some q))
  | some (.inr s) => narrow (.inr s)

def mod3 (n : ℕ) : Fin 3 := ⟨n%3,by omega⟩

def count (b : Bool) : Rule (Fin 3) (bits K) := fun q c => (if b then q else mod3 (q.val+1),c)

theorem counted (l : List (Col K)) : both count 0 l = (mod3 l.length,l) := by
  have walkEq (b : Bool) (r : List (Col K)) (i : Fin 3) :
      walk (count b) i r = (if b then i else mod3 (i.val+r.length),r) := by
    induction r generalizing i with
    | nil => cases b <;> simp [walk,mod3,Nat.mod_eq_of_lt i.isLt]
    | cons a r ih =>
      cases b <;> simp [walk,count,ih,mod3,Nat.mod_add_mod,add_assoc,add_comm]
  simp [both,walkEq,Sweep.flip,List.map_reverse,Function.comp_def,Mont.rev_rev]

def turn : PC (Fin 3) (bits K) → Place K S
  | .done m => if m=0 then wide (LucasTileSingle.entry K 3 S) else narrow (LucasBridge.start K S)
  | p => .inl p

def entry (K : ℕ) (S : Type) : Place K S := .inl (.enter false 0)
variable (d : Codec K) (e : Codec (K*3)) (out : S) (next : S → Cmd (Place K S))

noncomputable def program : Place K S → Cmd (Place K S)
  | .inl p => command count turn p
  | .inr (.inl none) => .getB (choose (wide (LucasTileSingle.entry K 3 S)) (narrow (.inr out)))
  | .inr (.inl (some p)) => command (LucasTileSweep.rule (LucasTiles.encode d e) (step e))
      (wide ∘ LucasTileSingle.send) p
  | .inr (.inr (.inl (.inl p))) => .getB (fun o => narrow (LucasBridge.branch out p o))
  | .inr (.inr (.inl (.inr (m,p)))) => command (LucasBridge.engine d m) (narrow ∘ LucasBridge.wire out m) p
  | .inr (.inr (.inr s)) => next s

theorem connect : Connected (program d e out next) count turn := by
  intro p hp
  cases p with
  | done s => exact (hp s rfl).elim
  | _ => rfl

theorem group : Connected (program d e out next)
    (LucasTileSweep.rule (LucasTiles.encode d e) (step e)) (wide ∘ LucasTileSingle.send) := by
  intro p hp
  cases p with
  | done s => exact (hp s rfl).elim
  | _ => rfl

theorem pair (m : Mode) : Connected (program d e out next) (LucasBridge.engine d m)
    (narrow ∘ LucasBridge.wire out m) := by
  intro p hp
  cases p with
  | done s => exact (hp s rfl).elim
  | _ => rfl

def meter (N : ℕ) (u a : Bits) : LucasBridge.Meter d out N (cost (bits K) N) where
  holds q l b tree := Runs (program d e out next) (narrow q) u (stack l a) b tree
  read p l b tree r := Runs.getB (j := fun o => narrow (LucasBridge.branch out p o)) rfl r
  round m s l b tree hl r := by
    rw [← hl]
    apply both_runs (pair d e out next m) l (q := (s,none,none))
    rw [LucasBridge.engine,LucasWatch.attached]
    exact r

private theorem one {D : ℕ} (h : LucasBridge.Meter d out 1 D)
    (ho : Odd n) (hr : 4*n ≤ (2^K)^1) (hx : x < 2*n) (hv : x ≡ (2^K)^1*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^1*v^(2^(t+1)) [MOD n] →
      h.holds (.inr out) (ready d 1 z n) b tree) :
    h.holds (LucasBridge.start K S) (ready d 1 x n) (tape t b)
      (timed ((t+1)*(D+1)) tree) := by
  obtain ⟨f⟩ := MulDigit.codec_exists K
  induction t generalizing x v
  all_goals
    obtain ⟨len,hw⟩ := groupStep f d (by omega : 0<n) hr hx (by decide : 0<1)
    rw [ite_eq_right (by decide : ¬ 0+2<1)] at hw
    obtain ⟨hz,hc⟩ := Mont.redc ho hr hx hx
    have he := LucasWatch.liftSquare ho hv hc
    rw [show ∀ i, (i+1)*(D+1)=D+(i*(D+1)+1) by intro i;ring,timed_add]
    apply h.round .pair (sched K 1 x 0) _ _ _ len
    dsimp only
    rw [show decide (Mode.pair=Mode.cross)=false by rfl,LucasBridge.after,
      ite_eq_right (by decide : Mode.pair ≠ Mode.last),hw.1,ite_eq_left rfl,hw.2,timed_succ]
    apply h.read
  case zero => rw [zero_mul]; exact r _ hz (by simpa using he)
  case succ i ih =>
    simp only [tape,List.replicate_succ,List.cons_append,List.head?_cons,List.tail_cons,
      LucasBridge.branch,Option.getD_some,ite_true]
    apply ih hz he
    intro z h₁ h₂
    apply r z h₁
    rw [pow_succ' 2 (i+1),pow_mul v]
    exact h₂

def total (K N L : ℕ) := cost (bits K) N +
  if N%3=0 then LucasTileSingle.total K 3 (N/3) L
  else if N=1 then L*(cost (bits K) N+1) else LucasBridge.total K N L

theorem run (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^N*v^(2^(t+1)) [MOD n] →
      Runs (program d e out next) (narrow (.inr out)) u (stack (ready d N z n) a) b tree) :
    Runs (program d e out next) (entry K S) u (stack (ready d N x n) a) (tape t b)
      (timed (total K N (t+1)) tree) := by
  rw [total,timed_add]
  have eq : (mod3 N = 0) ↔ N%3=0 := by rw [Fin.ext_iff];rfl
  have h := fun tr => both_runs (tree := tr) (connect d e out next) (ready d N x n) (q := 0) (a := a) (b := tape t b) (x := u)
  simp only [counted,LucasCache.size,turn,eq] at h
  apply h
  split
  next hm =>
    have hn : 0 < N/3 := by omega
    have hh : N = 3*(N/3) := by omega
    generalize hq : N/3 = M at *
    subst N
    exact LucasTileSingle.execute d e out (group d e out next) rfl hn ho hr hx hv r
  next =>
    split
    next h1 =>
      subst N
      exact one d out (meter d e out next 1 u a) ho hr hx hv r
    next => exact LucasBridge.paid (meter d e out next N u a) (by omega) ho hr hx hv r

end BitRace.EF.Criterion.LucasTileDispatch

import BitRace.Replay.Composite.SquareTest

/-! 第一次扫描同时生成被开方数和门槛比较，后面直接复用逐块开方和清理。 -/
namespace BitRace.Replay.Composite.SquareTest

open Radix Radix.Pre BitRace.Replay.Composite.Affine Columns
noncomputable section

abbrev Code (B : ℕ) := Option (Bool × Phase B)
variable {B : ℕ} [NeZero B] {n f u N k : ℕ} {P : Test}

/-- 新增入口只改变临时轨。附带的一位记录 n 是否越过严格门槛。 -/
def init (P : Test) (x : Vec R) : Vec (R ⊕ D B)
  | .inl (some .src) => P.c*x none + (P.d:ℤ)^2
  | .inl (some .mark) => 1
  | .inl t => x t
  | .inr _ => x none - (limit P : ℤ) - 1

def run (P : Test) : Code B → Vec R → Vec (R ⊕ D B)
  | none => init P
  | some (_,q) => Pre.eval (false,q)

def branch : Code B → Vec (R ⊕ D B) → Option (Code B)
  | none,v => some (some (decide (0 ≤ v (.inr (digit B 0))),.read .root))
  | some (ok,q),v => (jump q (fun j => v (Sum.map some id j))).map (fun r => some (ok,r))

def op (P : Test) (B : ℕ) [NeZero B] : Op R (D B) (Code B) where
  bias q := run P q 0
  lin q x i := run P q x i - run P q 0 i
  next := branch
  split := by
    intro q x y i
    rcases q with _|⟨b,q⟩
    · simp only [run]
      rcases i with (_|reg)|i
      · simp [init]
      · cases reg <;> simp [init]
        ring
      · simp [init]
    · exact (machine B).split (false,q) x y i

theorem val (q : Code B) (x : Vec R) (i : R ⊕ D B) :
    value (op P B) q x i = run P q x i := by simp [value,op]

variable {q v : Phase B} {x y : Vec Reg} {ok : Bool}

theorem copy (hn : n < 2^N) {r : Option (Phase B)}
    (h : Step (program B) N q x r y) :
    Step (op P B) N (some (ok,q)) (save n x) (r.map fun s => some (ok,s)) (save n y) := by
  refine ⟨fits_save hn h.fits,?_,?_⟩
  · rw [show (op P B).next = branch from rfl,branch]
    have he : (fun j => value (op P B) (some (ok,q)) (save n x) (Sum.map some id j) / 2^N) =
        (fun j => value (program B) q x j / 2^N) := by
      funext j
      cases j <;> simp only [Sum.map,val,Radix.val,run,Pre.eval,special] <;> rfl
    rw [he]
    exact congrArg (Option.map (fun s => some (ok,s))) h.go
  · intro t
    rw [val]
    cases t with
    | none => exact mod_of_eq rfl hn
    | some i =>
      have := h.out i
      rw [Radix.val] at this
      exact this

theorem lift_path (hn : n < 2^N) (h : Path (program B) N q x k v y) :
    Path (op P B) N (some (ok,q)) (save n x) k (some (ok,v)) (save n y) := by
  induction h with
  | refl => exact .refl _ _
  | cons hu _ ih => exact .cons (copy hn hu) ih

structure Space (N f u : ℕ) : Prop where
  hf : 0 < f
  fit : f < 2^N
  cap : u < 2^N

theorem Space.one (h : Space N f u) : 1 < 2^N := lt_of_le_of_lt h.hf h.fit
theorem Space.start (h : Space N f u) : Fits N (input f u) :=
  fits h.fit h.cap (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)

theorem Space.finish (h : Space N f u) (ok : Bool) :
    Step (program B) N (.clear ok) (input f u) none (input f u) := by
  apply step_of h.start h.start _ rfl
  intro t
  cases t <;> rfl

theorem begin_pass (hn : n < 2^N) (h : Space N f u) (ht : target P n < 2^N) :
    Step (op P B) N none (save n (input f u))
      (some (some (decide (limit P < n),.read .root)))
      (save n (frame f u 0 0 (target P n) 1 0 0)) := by
  have hz : 0 < 2^N := by positivity
  have hf := fits_save hn (fits h.fit h.cap hz hz ht h.one hz hz)
  refine ⟨fits_save hn h.start,?_,?_⟩
  · rw [show (op P B).next = branch from rfl,branch]
    simp only [val,run,init,save,pos_iff,Option.some.injEq,Prod.mk.injEq,
      and_true,decide_eq_decide]
    omega
  · intro t
    have he : run P (none : Code B) (save n (input f u)) (.inl t) =
        save n (frame f u 0 0 (target P n) 1 0 0) t := by
      rcases t with _|t
      · rfl
      cases t <;> simp [run,init,save,input,frame,target]
    rw [val,he]
    exact Int.emod_eq_of_lt (hf t).1 (hf t).2

def isSq (P : Test) (n : ℕ) := decide (rest .root 1 (target P n) = 0)

theorem pass (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (h : Space N f u) (ht : target P n < 2^N) :
    Path (op P B) N none (save n (input f u)) (3*k+2)
      (some (decide (limit P < n),.clear (isSq P n))) (save n (input f u)) := by
  have hz : 0 < 2^N := by positivity
  have hr : Room N f u 0 0 (target P n) .root := ⟨h.hf,h.fit,h.cap,hz,hz,ht,by simp⟩
  have endStep : Step (program B) N (.endOf .root)
      (frame f u 0 0 0 0 (main .root f 0 (target P n)) (rest .root f (target P n)))
      (some (.clear (isSq P n))) (input f u) := by
    apply step_of (hr.store hz hz le_rfl) h.start
    · intro t
      cases t <;> simp [raw,frame,input]
    · simp only [jump,raw,frame,pos_iff,neg_nonneg,isSq,rest]
      simp; rfl
  rw [show 3*k+2 = (3*k+(0+1))+1 by omega]
  exact .cons (begin_pass hn h ht) ((lift_path hn (stream hb hk he hr)).join
    (.cons (copy hn endStep) (.refl _ _)))

end
end BitRace.Replay.Composite.SquareTest

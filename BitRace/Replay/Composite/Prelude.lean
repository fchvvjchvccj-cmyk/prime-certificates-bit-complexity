import BitRace.Replay.Composite.Clock

/-! 保留原整数，先除 n−1，再检查余数。候选不合法时放行，不能据此宣判合数。 -/
namespace BitRace.Replay.Composite.Radix.Pre

open BitRace.Replay.Composite.Affine

abbrev R := Option Reg
abbrev Stage (B : ℕ) := Bool × Phase B
variable {B : ℕ} [NeZero B]

def save (n : ℕ) (x : Vec Reg) : Vec R
  | none => n
  | some t => x t

def project (x : Vec R) : Vec Reg := fun t => x (some t)

def special : Stage B → Bool
  | (true,.init) | (true,.endOf .div) => true
  | _ => false

def initial (q : Phase B) (x : Vec R) (t : Reg) : ℤ :=
  match q with
  | .init => match t with
    | .f => x (some .f)
    | .src => x none - 1
    | .mark => 1
    | _ => 0
  | _ => match t with
    | .f => x (some .f)
    | .u => x (some .a)
    | _ => 0

def eval (q : Stage B) (x : Vec R) : Vec (R ⊕ D B) := fun j =>
  match j with
  | .inl none => x none
  | .inl (some t) =>
    if special q then initial q.2 x t
    else raw q.2 (project x) (.inl t)
  | .inr i =>
    if special q then -x (some .r) else raw q.2 (project x) (.inr i)

def next (q : Stage B) (v : Vec (R ⊕ D B)) : Option (Stage B) :=
  if special q then
    match q.2 with
    | .init => some (true,.read .div)
    | _ => if 0 ≤ v (.inr (digit B 0)) then some (false,.init) else some (false,.clear false)
  else (jump q.2 (fun j => v (Sum.map some id j))).map (Prod.mk q.1)

theorem raw_split (q : Phase B) (x y : Vec Reg) (i : Reg ⊕ D B) :
    raw q (fun t => x t + 2*y t) i - raw q 0 i =
      raw q x i - raw q 0 i + 2*(raw q y i - raw q 0 i) :=
  (program B).split q x y i

def machine (B : ℕ) [NeZero B] : Op R (D B) (Stage B) where
  bias q := eval q 0
  lin q x i := eval q x i - eval q 0 i
  next := next
  split := by
    intro q x y i
    rcases i with (_|t)|i
    · simp [eval]
    · by_cases h : special q = true
      · simp only [eval,h,↓reduceIte]
        unfold initial
        repeat' split
        all_goals try simp only [Pi.zero_apply]
        all_goals ring
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]
        exact raw_split _ (project x) (project y) _
    · by_cases h : special q = true
      · simp only [eval,h,↓reduceIte,Pi.zero_apply]
        ring
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]
        exact raw_split _ (project x) (project y) _

theorem val (q : Stage B) (x : Vec R) (i : R ⊕ D B) :
    value (machine B) q x i = eval q x i := by simp [value,machine]

variable {n N k f : ℕ} {q v : Phase B} {x y : Vec Reg}

theorem fits_save (hn : n < 2^N) (h : Fits N x) : Fits N (save n x) := by
  intro t
  cases t with
  | none => exact ⟨Int.natCast_nonneg _,by change (n:ℤ) < _; exact_mod_cast hn⟩
  | some i => exact h i

theorem copy_step (hn : n < 2^N) {u : Option (Phase B)} {b : Bool}
    (hs : special (b,q) = false) (h : Step (program B) N q x u y) :
    Step (machine B) N (b,q) (save n x) (u.map (Prod.mk b)) (save n y) := by
  refine ⟨fits_save hn h.fits,?_,?_⟩
  · rw [show (machine B).next = next from rfl]
    have he : (fun j => value (machine B) (b,q) (save n x) (Sum.map some id j) / 2^N) =
        (fun j => value (program B) q x j / 2^N) := by
      funext j
      cases j <;> simp only [Sum.map,val,Radix.val,eval,hs] <;> rfl
    unfold next
    rw [ite_eq_right (by simp [hs]),he]
    exact congrArg (Option.map (Prod.mk b)) h.go
  · intro t
    rw [val]
    cases t with
    | none => exact mod_of_eq rfl hn
    | some i =>
      have := h.out i
      rw [Radix.val] at this
      simp only [eval,hs]
      exact this

theorem copy_path (hn : n < 2^N) (h : Path (program B) N q x k v y) :
    Path (machine B) N (false,q) (save n x) k (false,v) (save n y) := by
  induction h with
  | refl => exact .refl _ _
  | cons hu _ ih => exact .cons (copy_step hn (b := false) rfl hu) ih

theorem src_step (hn : n < 2^N) {i : ℕ} (hb : 1 < B) (he : (B^2)^k = 2^N)
    (hi : i < k) (h : Room N f 0 0 0 (n-1) .div) :
    Path (machine B) N (true,.read .div) (save n (state .div B N f 0 0 0 (n-1) i))
      3 (true,if i+1 = k then .endOf .div else .read .div)
      (save n (state .div B N f 0 0 0 (n-1) (i+1))) := by
  have h₀ := one hb he hi h
  cases h₀ with
  | @cons _ _ s _ _ _ _ h₁ tail =>
    have hp := h₁.go
    rw [show (program B).next = jump from rfl,jump] at hp
    obtain rfl := Option.some.inj hp
    cases tail with
    | @cons _ _ v _ _ _ _ h₂ tail =>
      have hp := h₂.go
      rw [show (program B).next = jump from rfl,jump] at hp
      obtain rfl := Option.some.inj hp
      cases tail with
      | cons h₃ tail =>
        cases tail
        exact .cons (copy_step hn (b := true) rfl h₁)
          (.cons (copy_step hn (b := true) rfl h₂)
          (.cons (copy_step hn (b := true) rfl h₃) (.refl _ _)))

theorem divide (hn : n < 2^N) (hb : 1 < B) (hk : 0 < k)
    (he : (B^2)^k = 2^N) (h : Room N f 0 0 0 (n-1) .div) :
    Path (machine B) N (true,.read .div) (save n (frame f 0 0 0 (n-1) 1 0 0))
      (3*k) (true,.endOf .div) (save n (frame f 0 0 0 0 0 ((n-1)/f) ((n-1)%f))) := by
  have hs (i : ℕ) (hi : i ≤ k) :
      Path (machine B) N (true,.read .div) (save n (state .div B N f 0 0 0 (n-1) 0)) (3*i)
        (true,if i = k then .endOf .div else .read .div)
        (save n (state .div B N f 0 0 0 (n-1) i)) := by
    induction i with
    | zero =>
      rw [ite_eq_right (by omega),mul_zero]
      exact .refl _ _
    | succ i ih =>
      have h₁ := ih (by omega)
      rw [ite_eq_right (by omega)] at h₁
      rw [Nat.mul_succ]
      exact h₁.join (src_step hn hb he hi h)
  have hN : 1 < 2^N := by have := h.hf; have := h.fcap; omega
  simpa [state,buf,flag,pref,he,Nat.mod_eq_of_lt h.input,Nat.mod_eq_of_lt hN,
    Nat.div_eq_of_lt h.input,Nat.mul_div_cancel_left _ (by omega : 0 < 2^N),main,rest] using hs k le_rfl

end BitRace.Replay.Composite.Radix.Pre

import BitRace.Replay.Composite.Stream

namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine

variable {B : ℕ} [NeZero B] {n f u s p k : ℕ}

/-- 入口只给出 F、u，其余六轨清零。 -/
def input (f u : ℕ) := frame f u 0 0 0 0 0 0
def sumKey (f u : ℕ) := (u-1)%f+1
def prodKey (f u : ℕ) := (u-1)/f

structure Valid (n f u : ℕ) : Prop where
  hf : 0 < f
  hu : 0 < u
  fit : f < 2^n
  cap : u < 2^n
  product : f*u < 2^n

theorem Valid.sum_le (h : Valid n f u) : sumKey f u ≤ f := Nat.mod_lt _ h.hf

theorem Valid.prod_lt (h : Valid n f u) : prodKey f u < 2^n := by
  exact (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt h.cap)

theorem Valid.one (h : Valid n f u) : 1 < 2^n := by have := h.hf; have := h.fit; omega

theorem Valid.start (h : Valid n f u) : Fits n (input f u) :=
  fits h.fit h.cap (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)

theorem Valid.sq (h : Valid n f u) : sumKey f u * sumKey f u < 2^n :=
  (Nat.mul_le_mul h.sum_le (show sumKey f u ≤ u by
    have := Nat.mod_le (u-1) f
    have := h.hu
    unfold sumKey
    omega)).trans_lt h.product

theorem step_of {q : Phase B} {x y : Vec Reg} {v : Option (Phase B)}
    (hx : Fits n x) (hy : Fits n y) (he : ∀ t, raw q x (.inl t) = y t)
    (hj : jump q (fun i => raw q x i / 2^n) = v) :
    Step (program B) n q x v y := by
  refine ⟨hx,?_,fun t => ?_⟩
  · simp only [val]
    exact hj
  · rw [val,he]
    exact same hy t

theorem terminal (h : Valid n f u) (ok : Bool) {x : Vec Reg}
    (hx : Fits n x) (xf : x .f = f) (xu : x .u = u) :
    Step (program B) n (.clear ok) x none (input f u) := by
  apply step_of hx h.start _ rfl
  intro t
  cases t <;> simp [raw,input,frame,xf,xu]

theorem square_path (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^n)
    (h : Valid n f u) :
    Path (program B) n .init (input f u) (6*k+2) (.endOf .mul)
      (frame f u (sumKey f u) (prodKey f u) 0 0 (sumKey f u * sumKey f u) 0) := by
  have h₀ : 0 < 2^n := by positivity
  have hu := h.hu
  have hw : u-1 < 2^n := (Nat.sub_le _ _).trans_lt h.cap
  have hs := h.sum_le.trans_lt h.fit
  have dv : Room n f u 0 0 (u-1) .div := ⟨h.hf,h.fit,h.cap,h₀,h₀,hw,by simp⟩
  have mul : Room n f u (sumKey f u) (prodKey f u) (sumKey f u) .mul :=
    ⟨h.hf,h.fit,h.cap,hs,h.prod_lt,hs,fun _ => h.sq⟩
  have h₁ : Step (program B) n .init (input f u) (some (.read .div))
      (frame f u 0 0 (u-1) 1 0 0) := by
    apply step_of h.start (fits h.fit h.cap h₀ h₀ hw h.one h₀ h₀) _ rfl
    intro t
    cases t <;> simp [raw,input,frame,Nat.cast_sub hu]
  have h₂ : Step (program B) n (.endOf .div)
      (frame f u 0 0 0 0 (main .div f 0 (u-1)) (rest .div f (u-1)))
      (some (.read .mul)) (frame f u (sumKey f u) (prodKey f u) (sumKey f u) 1 0 0) := by
    apply step_of (dv.store h₀ h₀ le_rfl) (fits h.fit h.cap hs h.prod_lt hs h.one h₀ h₀) _ rfl
    intro t
    cases t <;> simp [raw,frame,sumKey,prodKey,main,rest]
  rw [show 6*k+2 = (3*k+(3*k+1))+1 by omega]
  exact .cons h₁ ((stream hb hk he dv).join (.cons h₂ (stream hb hk he mul)))

/-- 奇偶位已由平方等式决定，有限控制不需要单独保存这一位。 -/
theorem parity {d : ℕ} (h : d^2+4*p = s^2) : d%2 = s%2 := by
  have eq := congrArg (fun t : ℕ => t%2) h
  change (d^2+4*p)%2 = s^2%2 at eq
  rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod s, Nat.mul_mod 4] at eq
  rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with hd|hd <;>
    rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with hs|hs <;>
      simp [hd,hs] at eq ⊢

theorem hit_iff :
    Hit f u 0 ↔ 4*prodKey f u ≤ sumKey f u ^ 2 ∧ 0 < prodKey f u ∧
      rest .root f (sumKey f u ^ 2-4*prodKey f u) = 0 := by
  simp only [Hit,mul_zero,add_zero,Nat.sub_zero,Roots,rest]
  change (0 < prodKey f u ∧ 0 < prodKey f u ∧
    ∃ d, d^2+4*prodKey f u = sumKey f u ^ 2 ∧ d%2 = sumKey f u %2) ↔ _
  constructor
  · rintro ⟨hp,_,d,he,_⟩
    refine ⟨by omega,hp,?_⟩
    rw [show sumKey f u ^ 2 - 4*prodKey f u = d^2 by omega,Nat.sqrt_eq']
    omega
  · rintro ⟨hl,hp,he⟩
    let d := (sumKey f u ^ 2 - 4*prodKey f u).sqrt
    have ht : d^2 ≤ sumKey f u ^ 2 - 4*prodKey f u := by rw [sq]; exact Nat.sqrt_le _
    have hd : d^2 + 4*prodKey f u = sumKey f u ^ 2 := by unfold d at *; omega
    exact ⟨hp,hp,d,hd,parity hd⟩

def ready (f u : ℕ) := 4*prodKey f u ≤ sumKey f u ^ 2 ∧ 0 < prodKey f u

instance (f u : ℕ) : Decidable (ready f u) := by unfold ready; infer_instance

def trips (k f u : ℕ) := if ready f u then 9*k+5 else 6*k+4

abbrev result (f u : ℕ) := Digits.test f u 0

def squareOut (f u : ℕ) :=
  frame f u (sumKey f u) (prodKey f u) 0 0 (sumKey f u * sumKey f u) 0

theorem enter_root (B : ℕ) [NeZero B] (n f u : ℕ) :
    jump (B := B) (.endOf .mul) (fun i => raw (B := B) (.endOf .mul)
      (squareOut f u) i / 2^n) =
      if ready f u then some (.read .root) else some (.clear false) := by
  simp only [jump,raw,squareOut,frame,pos_iff,sub_nonneg,ready,sq]
  norm_cast

theorem upto_clear (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^n)
    (h : Valid n f u) :
    ∃ x, Path (program B) n .init (input f u) (trips k f u-1) (.clear (result f u)) x ∧
      Step (program B) n (.clear (result f u)) x none (input f u) := by
  have h₀ : 0 < 2^n := by positivity
  have hs := h.sum_le.trans_lt h.fit
  have hx : Fits n (squareOut f u) := fits h.fit h.cap hs h.prod_lt h₀ h₀ h.sq h₀
  have hh := square_path hb hk he h
  have hj := enter_root B n f u
  by_cases hr : ready f u
  · rw [ite_eq_left hr] at hj
    let w := sumKey f u ^ 2 - 4*prodKey f u
    have hw : w < 2^n := (Nat.sub_le _ _).trans_lt (by rw [sq]; exact h.sq)
    have hroom : Room n f u (sumKey f u) (prodKey f u) w .root :=
      ⟨h.hf,h.fit,h.cap,hs,h.prod_lt,hw,by simp⟩
    have h₃ : Step (program B) n (.endOf .mul) (squareOut f u)
        (some (.read .root)) (frame f u (sumKey f u) (prodKey f u) w 1 0 0) := by
      apply step_of hx (fits h.fit h.cap hs h.prod_lt hw h.one h₀ h₀) _ hj
      intro t
      cases t <;> simp [raw,frame,squareOut,w,Nat.cast_sub (show 4*prodKey f u ≤ sumKey f u * sumKey f u by rw [← sq]; exact hr.1),sq]
    have h₄ : Step (program B) n (.endOf .root)
        (frame f u (sumKey f u) (prodKey f u) 0 0 (main .root f (sumKey f u) w)
          (rest .root f w)) (some (.clear (result f u))) (input f u) := by
      apply step_of (hroom.store h₀ h₀ le_rfl) h.start
      · intro t
        cases t <;> simp [raw,frame,input]
      · simp only [jump,raw,frame,pos_iff,neg_nonneg,Option.some.injEq,Phase.clear.injEq]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,Digits.test_iff,hit_iff]
        have := hr.1
        have := hr.2
        unfold w
        omega
    refine ⟨input f u,?_,terminal h _ h.start rfl rfl⟩
    rw [trips,ite_eq_left hr,show 9*k+5-1=(6*k+2)+(3*k+(0+1)+1) by omega]
    exact hh.join (.cons h₃ ((stream hb hk he hroom).join (.cons h₄ (.refl _ _))))
  · rw [ite_eq_right hr] at hj
    let x := fun t : Reg => raw (B := B) (.endOf .mul) (squareOut f u) (.inl t) % 2^n
    have hx' : Fits n x := fun _ =>
      ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
    have h₃ : Step (program B) n (.endOf .mul) (squareOut f u) (some (.clear false)) x := by
      refine ⟨hx,?_,fun t => by rw [val]⟩
      simp only [val]
      exact hj
    have miss : result f u = false := by
      simp only [Bool.eq_false_iff,result,ne_eq,Digits.test_iff,hit_iff]
      exact fun h' => hr ⟨h'.1,h'.2.1⟩
    rw [miss,trips,ite_eq_right hr,show 6*k+4-1=(6*k+2)+(0+1) by omega]
    exact ⟨x,hh.join (.cons h₃ (.refl _ _)),terminal h false hx'
      (same hx .f) (same hx .u)⟩

end BitRace.Replay.Composite.Radix

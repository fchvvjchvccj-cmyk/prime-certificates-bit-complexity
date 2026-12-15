import BitRace.Replay.Composite.Advance

namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine

variable {B : ℕ} [NeZero B] {n f u s p w k i : ℕ}

structure Room (n f u s p w : ℕ) (m : Mode) : Prop where
  hf : 0 < f
  fcap : f < 2^n
  ucap : u < 2^n
  scap : s < 2^n
  pcap : p < 2^n
  input : w < 2^n
  mul : m = .mul → w*s < 2^n

variable {m : Mode}

theorem Room.main_lt (h : Room n f u s p w m) {v : ℕ} (hv : v ≤ w) :
    main m f s v < 2^n := by
  cases m with
  | div => exact (Nat.div_le_self _ _).trans_lt (hv.trans_lt h.input)
  | root => exact (Nat.sqrt_le_self _).trans_lt (hv.trans_lt h.input)
  | mul => exact (Nat.mul_le_mul_right _ hv).trans_lt (h.mul rfl)

theorem Room.rest_lt (h : Room n f u s p w m) {v : ℕ} (hv : v ≤ w) :
    rest m f v < 2^n := by
  cases m with
  | div => exact (Nat.mod_lt v h.hf).trans h.fcap
  | root => exact (Nat.sub_le _ _).trans_lt (hv.trans_lt h.input)
  | mul => exact pow_pos (by decide) _

theorem Room.store (h : Room n f u s p w m) {z t v : ℕ} (hz : z < 2^n)
    (ht : t < 2^n) (hv : v ≤ w) :
    Fits n (frame f u s p z t (main m f s v) (rest m f v)) :=
  fits h.fcap h.ucap h.scap h.pcap hz ht (h.main_lt hv) (h.rest_lt hv)

/-- 已读前缀由整数商描述。剩余位在原轨道上向高位移动。 -/
def pref (B n w i : ℕ) := (B^2)^i*w/2^n
def buf (B n w i : ℕ) := (B^2)^i*w%2^n
def flag (B n i : ℕ) := (B^2)^i%2^n

theorem pref_le (he : (B^2)^k = 2^n) (hi : i ≤ k) (w : ℕ) : pref B n w i ≤ w := by
  have h := Nat.pow_le_pow_right (pow_pos (NeZero.pos B) 2) hi
  rw [he] at h
  unfold pref
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right w h)).trans_eq
    (Nat.mul_div_cancel_left w (by positivity))

theorem shifted (B n w i : ℕ) :
    B^2*pref B n w i + B^2*buf B n w i/2^n = pref B n w (i+1) ∧
    B^2*buf B n w i%2^n = buf B n w (i+1) := by
  have h : 0 < 2^n := by positivity
  have e : (B^2)^(i+1)*w = B^2*buf B n w i + 2^n*(B^2*pref B n w i) := by
    unfold buf pref
    rw [pow_succ']
    have hh := congrArg (fun z : ℕ => B^2*z) (Nat.div_add_mod ((B^2)^i*w) (2^n))
    nlinarith only [hh]
  unfold pref buf at *
  rw [e,Nat.add_mul_div_left _ _ h,Nat.add_mul_mod_self_left]
  exact ⟨add_comm _ _,rfl⟩

omit [NeZero B] in
theorem flag_step (hb : 1 < B) (he : (B^2)^k = 2^n) (hi : i < k) :
    B^2*flag B n i%2^n = flag B n (i+1) ∧
    (B^2*flag B n i/2^n ≠ 0 ↔ i+1 = k) := by
  have h : 1 < B^2 := by nlinarith
  have lt := Nat.pow_lt_pow_right h hi
  rw [he] at lt
  unfold flag
  rw [Nat.mod_eq_of_lt lt,← pow_succ']
  refine ⟨rfl,?_⟩
  by_cases eq : i+1 = k
  · rw [eq,he,Nat.div_self (by positivity)]
    simp
  · have hlt := Nat.pow_lt_pow_right h (show i+1 < k by omega)
    rw [he] at hlt
    rw [Nat.div_eq_of_lt hlt]
    simp [eq]

def state (m : Mode) (B n f u s p w i : ℕ) :=
  frame f u s p (buf B n w i) (flag B n i)
    (main m f s (pref B n w i)) (rest m f (pref B n w i))

theorem one (hb : 1 < B) (he : (B^2)^k = 2^n) (hi : i < k)
    (h : Room n f u s p w m) :
    Path (program B) n (.read m) (state m B n f u s p w i) 3
      (if i+1 = k then .endOf m else .read m) (state m B n f u s p w (i+1)) := by
  have hn : 0 < 2^n := by positivity
  have h₁ := h.store (Nat.mod_lt ((B^2)^i*w) hn) (Nat.mod_lt ((B^2)^i) hn) (pref_le he hi.le w)
  have h₂ := h.store (Nat.mod_lt (B^2*buf B n w i) hn)
    (Nat.mod_lt (B^2*flag B n i) hn) (pref_le he hi.le w)
  have hd : B^2*buf B n w i/2^n < B^2 := by
    rw [Nat.div_lt_iff_lt_mul hn]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn) (by positivity)
  obtain ⟨e₁,e₂⟩ := shifted B n w i
  obtain ⟨e₃,e₄⟩ := flag_step hb he hi
  have hl := pref_le he (show i+1 ≤ k from hi) w
  rw [← e₁] at hl
  refine .cons (take_digit (B := B) m h₁) (.cons (pick_digit m _ h₂ hd)
    (.cons (save_digit m _ h.hf hd rfl rfl h₂ (h.main_lt hl) (h.rest_lt hl)) ?_))
  simp only [state,e₁,e₂,e₃,decide_eq_true_eq,e₄]
  exact .refl _ _

theorem stream (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^n)
    (h : Room n f u s p w m) :
    Path (program B) n (.read m) (frame f u s p w 1 0 0) (3*k)
      (.endOf m) (frame f u s p 0 0 (main m f s w) (rest m f w)) := by
  have hs (i : ℕ) (hi : i ≤ k) :
      Path (program B) n (.read m) (state m B n f u s p w 0) (3*i)
        (if i = k then .endOf m else .read m) (state m B n f u s p w i) := by
    induction i with
    | zero =>
      rw [ite_eq_right (by omega),mul_zero]
      exact .refl _ _
    | succ i ih =>
      have p₁ := ih (by omega)
      rw [ite_eq_right (by omega)] at p₁
      rw [Nat.mul_succ]
      exact p₁.join (one hb he hi h)
  have hn : 1 < 2^n := by have := h.hf; have := h.fcap; omega
  have ha := hs k le_rfl
  have hi : main m f s 0 = 0 := by cases m <;> simp [main]
  have hr : rest m f 0 = 0 := by cases m <;> simp [rest]
  simpa [state,buf,flag,pref,he,Nat.mod_eq_of_lt h.input,Nat.mod_eq_of_lt hn,
    Nat.div_eq_of_lt h.input,Nat.mul_div_cancel_left _ (by omega : 0 < 2^n),hi,hr] using ha

end BitRace.Replay.Composite.Radix

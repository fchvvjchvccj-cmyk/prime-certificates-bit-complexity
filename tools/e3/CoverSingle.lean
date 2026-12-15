import tools.e3.CoverOnes

/-! 证书只选一个标记时，单独使用二次下界。 -/
namespace BitRace.Replay.Composite.CoverOrder
open ShapeTest.Power BitRace.Marked.MontGuard
variable {b n p q t : ℕ}

theorem single (hp : p.Prime) (eq : n=p*q) (hn : 1 < n)
    (large : 54^t < p) (a : Pass n 2) (c : Bool) (v : Pass n (Marked.base [c])) :
    (t+1)^2 ≤ Nat.gcd (p-1) (q-1) := by
  let R := Finset.range (t+1)
  let B := R ×ˢ R
  let w := fun u : ℕ × ℕ => 2^u.1 * (Marked.base [c])^u.2
  have inj : Function.Injective w := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases c
    · have z : word (i,j,0)=word (k,l,0) := by
        simp only [word,pow_zero,mul_one]
        exact h
      simpa using unique_word z
    · have z : word (i,0,j)=word (k,0,l) := by
        simp only [word,pow_zero,mul_one]
        exact h
      simpa using unique_word z
  have good (x : ℕ) (hx : x ∈ B.image w) : x < p ∧ Pass n x := by
    obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hx
    simp only [B,R,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at mem
    refine ⟨?_,(a.pow i).mul (v.pow j)⟩
    change 2^i * (Marked.base [c])^j < p
    rw [show (54:ℕ)=2*27 by decide,mul_pow] at large
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) mem.1)
      ((Nat.pow_le_pow_left (show Marked.base [c] ≤ 27 by cases c <;> decide +kernel) j).trans
        (Nat.pow_le_pow_right (by decide) mem.2))) large
  have h := capacity hp eq hn (B.image w) (fun x hx => (good x hx).1)
    (fun x hx => (good x hx).2.1) (fun x hx => (good x hx).2.2)
  rw [Finset.card_image_of_injective _ inj] at h
  simpa only [B,R,Finset.card_product,Finset.card_range,sq] using h

theorem square (large : 240 ≤ b) (proper : 1 < q) (miss : ¬ JetGate.refuses b)
    (room : 27 < JetGate.floor b) (hp : p.Prime) (eq : ones b=p*q)
    (E : ℕ) (c : Bool)
    (pass : let v := decode (ones b) (2^E) (Marked.base [c]); v^(ones b+1) ≡ v^2 [MOD ones b]) : (b/7+1)^2 < q := by
  let r := b/7
  have lt (j : ℕ) (h : 20 ≤ j) : 2*(j+1)^3 ≤ 2^j := by
    induction j,h using Nat.le_induction with
    | base => decide
    | succ j h ih =>
      rw [pow_succ 2 j]
      have f := Nat.sub_add_cancel h
      generalize j-20 = u at f
      rw [← f] at ih ⊢
      nlinarith [Nat.zero_le (u^2),Nat.zero_le (u^3)]
  by_contra! h
  have hi : 54^r < p := by
    by_contra! bad
    have ps : p ≤ 2^(6*r) := by
      rw [pow_mul]
      exact bad.trans (Nat.pow_le_pow_left (by decide) _)
    have h' : q ≤ (r+1)^3 := h.trans (Nat.pow_le_pow_right (by omega : 0 < r+1) (by decide))
    have qs := (Nat.mul_le_mul_left 2 h').trans (lt r (by unfold r;omega))
    have u := Nat.mul_le_mul ps qs
    rw [← pow_add] at u
    have v := u.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6*r+r ≤ b by unfold r;omega))
    rw [show p*(2*q)=2*(p*q) by ring,← eq] at v
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b by omega)
    unfold ones at v
    omega
  have hn : 1 < ones b := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
  have a := two (b:=b) (not_not.mp (fun h => miss (.inl h)))
  have raw := recover (x:=Marked.base [c]) hn
    (JetGate.coprime_below (by omega) miss (by cases c <;> decide +kernel)
      (lt_of_le_of_lt (by cases c <;> decide +kernel : Marked.base [c] ≤ 27) room))
    (a.pow E) pass
  have g := single hp eq hn hi a c raw
  have cap := Nat.le_of_dvd (by omega : 0 < q-1) (Nat.gcd_dvd_right (p-1) (q-1))
  unfold r at g
  omega


end BitRace.Replay.Composite.CoverOrder

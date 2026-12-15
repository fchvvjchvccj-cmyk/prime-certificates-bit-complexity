import tools.e3.CoverOrder

/-! 以同一模数下的两个原标记和二构造互异小整数。 -/
namespace BitRace.Replay.Composite.CoverOrder
variable {n p q t : ℕ}

def word (u : ℕ × ℕ × ℕ) := 2^u.1 * 19^u.2.1 * 27^u.2.2

theorem unique_word : Function.Injective word := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  change 2^i*19^j*27^k=2^a*19^b*27^c at h
  have f := congrArg (fun z : ℕ => z.factorization 2) h
  have g := congrArg (fun z : ℕ => z.factorization 19) h
  have z (x y w : ℕ) : (2^x*19^y*27^w : ℕ).factorization =
      x • (2 : ℕ).factorization + y • (19 : ℕ).factorization + w • (27 : ℕ).factorization := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow]
  rw [z,z] at f g
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    show (2 : ℕ).factorization 2=1 by decide +kernel,
    show (19 : ℕ).factorization 2=0 by decide +kernel,
    show (27 : ℕ).factorization 2=0 by decide +kernel,
    show (2 : ℕ).factorization 19=0 by decide +kernel,
    show (19 : ℕ).factorization 19=1 by decide +kernel,
    show (27 : ℕ).factorization 19=0 by decide +kernel,mul_zero,mul_one,zero_add,add_zero] at f g
  subst a
  subst b
  have e := Nat.mul_left_cancel (by positivity : 0 < 2^i*19^j) h
  have r : k=c := Nat.pow_right_injective (by decide : 2 ≤ 27) e
  rw [r]

def Pass (n a : ℕ) := a.Coprime n ∧ a^(n-1) ≡ 1 [MOD n]

theorem Pass.mul {a b : ℕ} (l : Pass n a) (r : Pass n b) : Pass n (a*b) := by
  refine ⟨l.1.mul_left r.1,?_⟩
  rw [mul_pow]
  simpa only [one_mul] using l.2.mul r.2

theorem Pass.pow {a : ℕ} (l : Pass n a) (i : ℕ) : Pass n (a^i) := by
  refine ⟨l.1.pow_left i,?_⟩
  rw [← pow_mul,mul_comm i,pow_mul]
  simpa only [one_pow] using l.2.pow i

theorem triple (hp : p.Prime) (eq : n=p*q) (hn : 1 < n)
    (large : 1026^t < p) (a : Pass n 2) (b : Pass n 19) (c : Pass n 27) :
    (t+1)^3 ≤ Nat.gcd (p-1) (q-1) := by
  let R := Finset.range (t+1)
  let B := R ×ˢ R ×ˢ R
  have good (x : ℕ) (hx : x ∈ B.image word) : x < p ∧ Pass n x := by
    obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hx
    simp only [B,R,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at mem
    refine ⟨?_,((a.pow i).mul (b.pow j)).mul (c.pow k)⟩
    change 2^i*19^j*27^k < p
    rw [show (1026:ℕ)=2*19*27 by decide,mul_pow,mul_pow] at large
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) mem.1) (Nat.pow_le_pow_right (by decide) mem.2.1))
      (Nat.pow_le_pow_right (by decide) mem.2.2)) large
  have h := capacity hp eq hn (B.image word) (fun x hx => (good x hx).1)
    (fun x hx => (good x hx).2.1) (fun x hx => (good x hx).2.2)
  rw [Finset.card_image_of_injective _ unique_word] at h
  simp only [B,R,Finset.card_product,Finset.card_range] at h
  rwa [show (t+1)^3=(t+1)*((t+1)*(t+1)) by ring]

end BitRace.Replay.Composite.CoverOrder

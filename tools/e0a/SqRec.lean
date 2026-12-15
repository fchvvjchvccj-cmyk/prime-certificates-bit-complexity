import ShiftTags
namespace BitRace.Sq

def L (k a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i+2 => k*L k a b (i+1)-L k a b i

abbrev U (k : ℕ) := L k 0 1
abbrev V (k : ℕ) := L k 2 k
variable {k : ℕ}

theorem inc {a b : ℕ} (hk : 3≤k) (h : a<b) (i : ℕ) :
    L k a b i < L k a b (i+1) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [L]
    have := Nat.mul_le_mul_right (L k a b (i+1)) hk
    omega

theorem step {a b : ℕ} (hk : 3≤k) (h : a<b) (i : ℕ) :
    L k a b (i+2)+L k a b i=k*L k a b (i+1) := by
  rw [L,Nat.sub_add_cancel]
  have := inc hk h i
  nlinarith

theorem rep {d x y : ℕ} (p : Plus.Path k d x y) :
    ∃ j, x=d*U k j ∧ y=d*U k (j+1) := by
  induction p with
  | base => exact ⟨0,by simp [U,L],by simp [U,L]⟩
  | @next x y z p e ih =>
    obtain ⟨j,u,v⟩ := ih
    refine ⟨j+1,v,?_⟩
    rw [U,L,Nat.mul_sub,←mul_assoc,mul_comm d k,mul_assoc,←v,←u,←e]
    omega

structure Seq (k : ℕ) (f : ℕ → ℕ) : Prop where
  rule : ∀ i, f (i+2)+f i=k*f (i+1)

theorem su (hk : 3≤k) : Seq k (U k) := ⟨step hk (by decide)⟩
theorem sv (hk : 3≤k) : Seq k (V k) := ⟨step hk (by omega)⟩

theorem shift {f : ℕ → ℕ} (hk : 3≤k) (h : Seq k f) (n a : ℕ) :
    f (n+2*a)+f n=V k a*f (n+a) := by
  induction a using Nat.twoStepInduction generalizing n with
  | zero => simp [V,L,two_mul]
  | one => exact h.rule n
  | more a ih jh =>
    have t := congrArg (· * f (n+(a+2))) ((sv hk).rule a)
    have u := congrArg (V k (a+1)*·) (h.rule (n+a+1))
    have b := jh n
    have c := jh (n+2)
    have d := ih (n+2)
    simp only [mul_add,mul_one] at b c d ⊢
    ring_nf at t u b c d ⊢
    linarith

theorem twice (hk : 3≤k) (i : ℕ) :
    U k (2*i)=V k i*U k i ∧ V k (2*i)+2=V k i^2 := by
  constructor
  · simpa only [zero_add,show U k 0=0 from rfl,add_zero] using shift hk (su hk) 0 i
  · simpa only [zero_add,show V k 0=2 from rfl,pow_two] using shift hk (sv hk) 0 i

theorem triple (hk : 3≤k) (i : ℕ) :
    U k (3*i)+U k i=U k i*V k i^2 ∧ V k (3*i)+3*V k i=V k i^3 := by
  obtain ⟨a,b⟩ := twice hk i
  have c := shift hk (su hk) i i
  have d := shift hk (sv hk) i i
  rw [show i+2*i=3*i by omega,←two_mul,a] at c
  rw [show i+2*i=3*i by omega,←two_mul] at d
  constructor <;> nlinarith [congrArg (V k i*·) b]

theorem cycle {f : ℕ → ℕ} (h : Seq k f) (i : ℕ) :
    f (i+3) ≡ f i [MOD k+1] := by
  apply Nat.ModEq.add_right_cancel' (f (i+2)+f (i+1))
  have a := h.rule i
  have b := h.rule (i+1)
  rw [show f (i+3)+(f (i+2)+f (i+1))=(k+1)*f (i+2) by nlinarith,
    show f i+(f (i+2)+f (i+1))=(k+1)*f (i+1) by nlinarith]
  simp [Nat.ModEq]


theorem per {f : ℕ → ℕ} (h : Seq k f) (i : ℕ) :
    f i ≡ f (i%3) [MOD k+1] := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases l : i<3
    · rw [Nat.mod_eq_of_lt l]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
    exact (cycle h j).trans (by simpa using ih j (by omega))

theorem det (hk : 3≤k) (i : ℕ) :
    V k i^2+4*U k i^2=4+k^2*U k i^2 := by
  have b : (U k (i+1))^2+(U k i)^2=1+k*U k i*U k (i+1) := by
    induction i with
    | zero => simp [U,L]
    | succ i ih =>
      have s := (su hk).rule i
      nlinarith [congrArg (· * U k (i+2)) s,congrArg (· * U k i) s]
  have c : V k i+k*U k i=2*U k (i+1) := by
    clear b
    induction i using Nat.twoStepInduction with
    | zero => simp [U,V,L]
    | one => have t := (su hk).rule 0;change k+k*1=2*U k 2;change U k 2+0=k*1 at t;omega
    | more i a b =>
      linarith [(sv hk).rule i,(su hk).rule (i+1),congrArg (k*·) ((su hk).rule i),congrArg (k*·) b]
  nlinarith [congrArg (· ^2) c,congrArg (· * (k*U k i)) c]

theorem monoV (hk : 3≤k) (m : ℕ) : 2≤V k m := by
  induction m with
  | zero => exact le_rfl
  | succ m h => exact h.trans (inc hk (show 2<k by omega) m).le

end BitRace.Sq

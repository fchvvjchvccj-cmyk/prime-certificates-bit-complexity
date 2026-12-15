import RaceStripEarly

/-! 逐行核对实际访问路径，包括命中短路与局部平方剩余筛。
    此处的列表只供审计，不属于顺序执行时的存储布局。 -/
namespace BitRace.PlusTrace.EuclidStrip.Log

abbrev Entry := ℕ × ℕ × Bool

def check (L n : ℕ) (v : Entry) := row L n v.1 v.2.1 v.2.2

def path (L n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List Entry
  | 0,_,r,_,q,p => [(r,q,p)]
  | f+1,s,r,a,q,p =>
    (r,q,p)::(if row L n r q p || r==0 then []
      else path L n f r (s%r) q (a+s/r*q) (!p))

def steps (L n : ℕ) := path L n (2*L.size) L (n%L) 0 1 true

theorem faithful (L n f s r a q : ℕ) (p : Bool) :
    (path L n f s r a q p).any (check L n) = run L n f s r a q p ∧
    (path L n f s r a q p).length ≤ f+1 := by
  induction f generalizing s r a q p with
  | zero => simp [path,check,run]
  | succ f ih =>
    have ⟨h₁,h₂⟩ := ih r (s%r) q (a+s/r*q) (!p)
    rw [path,run,List.any_cons,List.length_cons]
    by_cases hr : r=0
    · simp [check,hr]
    cases h : row L n r q p <;> simp [check,h,hr,h₁,h₂]

def opens (n M r q : ℕ) (p : Bool) (z : ℕ) :=
  r != 0 && eligible (4*r*q*n) (if p then z else gap z M) p

def count (L n : ℕ) (v : Entry) :=
  let (r,q,p) := v
  let z := base L n r q p
  (opens n (L^2) r q p z).toNat+
    (if probe n (L^2) r q p z then 0 else (opens n (L^2) r q p (z+L^2)).toNat)

def roots (L n : ℕ) := ((steps L n).map (count L n)).sum

theorem count_le (L n : ℕ) (v : Entry) : count L n v ≤ 2 := by
  obtain ⟨r,q,p⟩ := v
  simp only [count]
  have ht (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := ht (opens n (L^2) r q p (base L n r q p))
  have := ht (opens n (L^2) r q p (base L n r q p+L^2))
  split <;> omega

theorem limit (L n : ℕ) : roots L n ≤ 2*(steps L n).length ∧
    (steps L n).length ≤ 2*L.size+1 := by
  refine ⟨?_,(faithful L n _ _ _ _ _ _).2⟩
  unfold roots
  induction steps L n with
  | nil => simp
  | cons v t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have := count_le L n v
    omega

theorem fewer {n s u G : ℕ} (h : useStrip n s u G=true) :
    roots (2^(s+2)*G) n < Cross.width (s+2) u G := by
  simp only [useStrip,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := limit (2^(s+2)*G) n
  exact lt_of_le_of_lt (h₁.trans (Nat.mul_le_mul_left _ h₂)) h.2.1

end BitRace.PlusTrace.EuclidStrip.Log

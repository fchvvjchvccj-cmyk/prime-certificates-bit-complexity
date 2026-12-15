import tools.e3.ForcePrime

/-! 只从 n−1 取小素数，不需要恢复隐藏乘数。 -/
namespace BitRace.Force
variable {n k L R B w p q : ℕ}

def publicPart (n B : ℕ) :=
  ∏ r ∈ (n-1).primeFactors.filter (fun r => r ≤ B), r

theorem covered (hn : 1 < n) (sq : Squarefree L) (dv : L ∣ n-1)
    (lim : ∀ r : ℕ, r.Prime → r ∣ L → r ≤ B) : L ∣ publicPart n B := by
  have sub : L.primeFactors ⊆ (n-1).primeFactors.filter (fun r => r ≤ B) := by
    intro r h
    obtain ⟨pr,a,_⟩ := Nat.mem_primeFactors.mp h
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,a.trans dv,by omega⟩,lim r pr a⟩
  have := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub
  rwa [Nat.prod_primeFactors_of_squarefree sq] at this

def Shape (n k L : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∃ d, d ∣ L ∧ p=1+k*d

theorem unique (h : Shape n k L) (cop : L.Coprime k) (inc : L ∣ R)
    (hp : p.Prime) (dv : p ∣ n) (used : R ∣ p-1) :
    p = 1+k*L := by
  obtain ⟨d,dd,e⟩ := h p hp dv
  rw [e,Nat.add_sub_cancel_left] at used
  exact (Nat.dvd_antisymm dd (cop.dvd_of_dvd_mul_left (inc.trans used))) ▸ e

theorem reject (hn : 1 < n) (h : Shape n k L) (cop : L.Coprime k)
    (inc : L ∣ R) (pos : 0 < R) (hp : p.Prime) (dp : p ∣ n)
    (hq : q.Prime) (dq : q ∣ n) (ne : p ≠ q) : ¬ Strict n R w := by
  intro ok
  have all {r : ℕ} (pr : r.Prime) := all_factors (by omega : 1 ≤ n) pos ok pr
  exact ne ((unique h cop inc hp dp (all hp dp)).trans (unique h cop inc hq dq (all hq dq)).symm)

theorem dynamic (hn : 1 < n) (sq : Squarefree L) (dv : L ∣ n-1)
    (lim : ∀ r : ℕ, r.Prime → r ∣ L → r ≤ B) (h : Shape n k L) (cop : L.Coprime k)
    (hp : p.Prime) (dp : p ∣ n) (hq : q.Prime) (dq : q ∣ n) (ne : p ≠ q) :
    ¬ Strict n (publicPart n B) w := by
  have pos : 0 < publicPart n B := by
    apply Finset.prod_pos
    intro r hr
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos
  exact reject hn h cop (covered hn sq dv lim) pos hp dp hq dq ne

end BitRace.Force

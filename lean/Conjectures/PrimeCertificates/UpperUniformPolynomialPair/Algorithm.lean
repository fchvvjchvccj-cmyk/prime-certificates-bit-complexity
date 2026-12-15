import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Grid

namespace UniformPair.Single

open Finset

variable {n r w : ℕ}

/-- 不求完整乘法阶，只排除前 w 个正指数。 -/
def Long (n r w : ℕ) := ∀ i < w, ¬ n^(i+1) ≡ 1 [MOD r]

/-- 存下小步的幂，同时把下一幂作为大步的公用乘数。 -/
def babies (base r : ℕ) : ℕ → ℕ → Std.HashSet ℕ → ℕ × Std.HashSet ℕ
  | 0, x, seen => (x, seen)
  | t+1, x, seen => babies base r t (x*base % r) (seen.insert x)

theorem babies_spec (n r t a : ℕ) (s : Std.HashSet ℕ) :
    let v := babies (n % r) r t (n^a % r) s
    v.1 = n^(a+t) % r ∧ ∀ y, y ∈ v.2 ↔ y ∈ s ∨ ∃ i < t, n^(a+i) % r = y := by
  induction t generalizing a s with
  | zero => simp [babies]
  | succ t ih =>
    rw [babies,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_succ]
    obtain ⟨e,h⟩ := ih (a+1) (s.insert (n^a % r))
    refine ⟨by rw [e,show a+1+t = a+(t+1) by omega],fun y => ?_⟩
    rw [h,Std.HashSet.mem_insert,beq_iff_eq]
    constructor
    · rintro ((eq|mem)|⟨i,hi,he⟩)
      · exact .inr ⟨0,by omega,eq⟩
      · exact .inl mem
      · exact .inr ⟨i+1,by omega,by rw [← he,show a+1+i = a+(i+1) by omega]⟩
    · rintro (mem|⟨_|i,hi,he⟩)
      · exact .inl (.inr mem)
      · exact .inl (.inl he)
      · exact .inr ⟨i,by omega,by rw [← he,show a+1+i = a+i.succ by omega]⟩

/-- 首次查询直接用已算好的步长，最后一次查询不再乘。 -/
def giants (step r : ℕ) (s : Std.HashSet ℕ) : ℕ → ℕ → Bool
  | 0, x => !(s.contains x)
  | t+1, x => if s.contains x then false else giants step r s t (x*step % r)

theorem giants_spec (n r b t a : ℕ) (s : Std.HashSet ℕ) :
    giants (n^b % r) r s t (n^(a*b) % r) = true ↔
      ∀ j ≤ t, n^((a+j)*b) % r ∉ s := by
  induction t generalizing a with
  | zero =>
    simp only [giants, Nat.le_zero, forall_eq, Nat.add_zero, ← Std.HashSet.contains_iff_mem]
    cases s.contains (n^(a*b) % r) <;> decide
  | succ t ih =>
    rw [giants]
    split
    · rename_i h
      exact iff_of_false (by decide) (fun all => all 0 (by omega) (Std.HashSet.contains_iff_mem.mp h))
    · rename_i miss
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_add,← Nat.succ_mul,ih]
      constructor
      · rintro h (_|j) hj
        · exact fun m => miss (Std.HashSet.contains_iff_mem.mpr m)
        · rw [show a+j.succ = a.succ+j by omega]
          exact h j (by omega)
      · intro h j hj
        rw [show a.succ+j = a+(j+1) by omega]
        exact h _ (by omega)

/-- 指数差 (j+1)b-i 恰好遍历 1 到 b²。反推时要能消去公共幂。 -/
theorem blocks_iff {b : ℕ} (cop : r.Coprime n) :
    (∀ j < b, ∀ i < b, n^(i:ℕ) % r ≠ n^((j+1)*b) % r) ↔ Long n r (b^2) := by
  constructor
  · intro h d hd he
    have hb : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd
    have hj : d/b < b := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← sq])
    let i := b-1-d % b
    have hm := Nat.mod_lt d hb
    have eq : i+(d+1) = (d/b+1)*b := by
      rw [Nat.succ_mul, mul_comm (d/b)]
      have := Nat.div_add_mod d b
      unfold i
      omega
    apply h _ hj i (by unfold i; omega)
    have e := he.symm.mul_left (n^i)
    rwa [mul_one,← pow_add,eq] at e
  · intro h j hj i hi he
    have lo : i < (j+1)*b := hi.trans_le (by rw [Nat.succ_mul]; omega)
    have up : (j+1)*b ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hj
    apply h ((j+1)*b-i-1) (by omega)
    apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right i)
    rw [← pow_add, mul_one, show i+((j+1)*b-i-1+1) = (j+1)*b by omega]
    exact he.symm

/-- 不互素时任何正次幂都不可能回到一，交给后续试除处理。 -/
def shared (n r b : ℕ) : Bool :=
  if b = 0 then true
  else if r.gcd n = 1 then
    let v := babies (n % r) r b (1 % r) ∅
    giants v.1 r v.2 (b-1) v.1
  else true

theorem shared_spec (n r b : ℕ) : shared n r b = true ↔ Long n r (b^2) := by
  unfold shared
  split
  · rename_i z
    simp [Long,z]
  rename_i hb
  split
  · rename_i cop
    let v := babies (n % r) r b (1 % r) ∅
    have spec := babies_spec n r b 0 ∅
    simp only [pow_zero,zero_add,Std.HashSet.not_mem_empty,false_or] at spec
    change giants v.1 r v.2 (b-1) v.1 = true ↔ _
    have e : v.1 = n^b % r := spec.1
    have step := giants_spec n r b (b-1) 1 v.2
    rw [one_mul] at step
    rw [e,step,← blocks_iff cop]
    simp only [v,spec.2,not_exists,not_and,← ne_eq]
    constructor
    · intro h j hj i hi
      rw [add_comm j]
      exact h j (by omega) i hi
    · intro h j hj i hi
      rw [add_comm 1]
      exact h j (by omega) i hi
  · rename_i bad
    refine iff_of_true rfl (fun i _ he => bad ?_)
    have c : r.Coprime (n^(i+1)) := by
      rw [Nat.coprime_comm, Nat.Coprime, he.gcd_eq, Nat.gcd_one_left]
    exact c.of_dvd_right (dvd_pow_self n (by omega))

end UniformPair.Single

import RaceCrossDecision

/-! 单个固定模数同时确定低三位和两种三进指数。采用低位先读的仿射累积。 -/
namespace BitRace.PlusTrace.Cross.Read

open Lift
variable {B : ℕ}

def modulus (B : ℕ) := 8*3^B
abbrev R (B : ℕ) := Fin (modulus B)
abbrev Tag (B : ℕ) := R B × R B
def cut (B v : ℕ) : R B := ⟨v%modulus B,Nat.mod_lt _ (by unfold modulus;positivity)⟩

def init (B : ℕ) : Tag B := (cut B 0,cut B 1)
def advance (t : Tag B) (b : Bool) : Tag B :=
  (cut B (t.1.val+t.2.val*b.toNat),cut B (t.2.val*2))

theorem fold (n : ℕ) (t : Tag B) :
    (n.bits.foldl advance t).1 = cut B (t.1.val+t.2.val*n) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    by_cases hn : n=0
    · subst n;apply Fin.ext;change t.1.val = (t.1.val+t.2.val*0)%modulus B
      rw [mul_zero,add_zero,Nat.mod_eq_of_lt t.1.isLt]
    have bit (b : Bool) (m : ℕ) (he : n=Nat.bit b m) :
        (n.bits.foldl advance t).1 = cut B (t.1.val+t.2.val*n) := by
      have hx := he
      rw [Nat.bit_val] at hx
      rw [he,Nat.bits_append_bit _ _ (by cases b <;> simp_all),List.foldl_cons,
        ih m (by omega),Nat.bit_val]
      apply Fin.ext
      simp only [advance,cut]
      rw [Nat.mod_add_mod,← Nat.add_mod_mod _ ((t.2.val*2%modulus B)*m),
        Nat.mod_mul_mod,Nat.add_mod_mod]
      congr 1
      ring
    rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
    · exact bit false m (by rw [Nat.bit_val];simp;omega)
    · exact bit true m (by rw [Nat.bit_val];simp;omega)

theorem head (n B : ℕ) : (n.bits.foldl advance (init B)).1 = cut B n := by
  have h : 1 < modulus B := by
    have : 0 < (3:ℕ)^B := by positivity
    unfold modulus;omega
  rw [fold]
  change cut B (0%modulus B+1%modulus B*n)=_
  rw [Nat.zero_mod,Nat.mod_eq_of_lt h,one_mul,zero_add]

def first (r : R B) := if r.val%4=3 then depth B (r.val-1) else 0
def second (r : R B) := depth B ((r.val+1)/4)

theorem tags (n B : ℕ) :
    (cut B n).val%8=n%8 ∧
    first (cut B n) = (if n%4=3 then depth B (n-1) else 0) ∧
    second (cut B n) = depth B ((n+1)/4) := by
  let r := cut B n
  have hm : r.val ≡ n [MOD 8*3^B] := Nat.mod_modEq _ _
  have h8 : r.val%8=n%8 := hm.of_dvd (dvd_mul_right _ _)
  have h4 : r.val%4=n%4 := by omega
  refine ⟨h8,?_,?_⟩
  · change first r = _
    rw [first,h4]
    split
    · apply Lift.Read.depth_eq
      exact Nat.ModEq.sub_right (by omega) (by omega) (hm.of_dvd (dvd_mul_left _ _))
    · rfl
  · apply Lift.Read.depth_eq
    have h : r.val+1 ≡ n+1 [MOD 3^B*4] :=
      (hm.add_right 1).of_dvd ⟨2,by ring⟩
    change (r.val+1)/4%3^B=(n+1)/4%3^B
    rw [← Nat.mod_mul_left_div_self,← Nat.mod_mul_left_div_self (n+1),show
      (r.val+1)%(3^B*4)=(n+1)%(3^B*4) from h]

def tagged (n : ℕ) (r : R B) := dispatch n (first r) (second r)

theorem exactTag (n B : ℕ) : tagged n (cut B n) = Cross.test B n := by
  obtain ⟨_,h₁,h₂⟩ := tags n B
  rw [tagged,h₁,h₂,Cross.test]
  by_cases h4 : n%4=3
  · rw [ite_eq_left h4]
  · simp [dispatch,h4]

end BitRace.PlusTrace.Cross.Read

import MultiScreen
import MultiIssue
import LucasFork
import MultiVerify

/-! 固定两组目标。表内根据模数与打包底数生成两份差值积，非法记录的第一份清零。 -/
namespace BitRace.OrbitEnd.Multi.Fork
open Credit EF.Criterion
open Replay.Composite.ShapeTest.Power (ones)

def make (n z : ℕ) (A : List Row) := A.map (issue n (z%n) (z/n))

def rowTest (n : ℕ) (r : Row) : Bool :=
  decide (r.q.Prime ∧ r.size ∣ n-1 ∧ Joint.power (r.x:ZMod n) r.size=1)

def score (n F : ℕ) : Bool :=
  decide (n.size ≤ (seed F).points) ||
    (decide (3≤n.size ∧ n.size%2=1 ∧ n=ones n.size ∧ n.size ≤ (seed F).points+8) &&
      clear n 64)

def guard (n : ℕ) (rs : List Row) :=
  decide (2≤n ∧ 1 < mass rs) && rs.all (rowTest n) && score n (mass rs)

def first (n z : ℕ) (A B : List Row) :=
  if guard n (make n z (A++B)) then (delta n (make n z A)).val else 0
def second (n z : ℕ) (B : List Row) := (delta n (make n z B)).val

def verdict (n z : ℕ) (A B : List Row) :=
  guard n (make n z (A++B)) && pass n (make n z (A++B))

variable {n z K N : ℕ} {rs A B : List Row}

theorem rowIff (r : Row) : rowTest n r=true ↔ GoodRow n r := by
  rw [rowTest,decide_eq_true_eq,Joint.powerEq,GoodRow]

theorem guardIff : guard n rs=true ↔
    (2≤n ∧ 1 < mass rs) ∧ (∀ r ∈ rs, GoodRow n r) ∧ score n (mass rs)=true := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,rowIff,and_assoc]

theorem enough (v : verdict n z A B=true) : n.Prime := by
  obtain ⟨h,ne⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨⟨two,big⟩,ok,price⟩ := guardIff.mp h
  have a := anchor two big ok (of_decide_eq_true ne)
  rw [score,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq] at price
  rcases price with l | ⟨⟨lo,odd,eq,s⟩,test⟩
  · exact mixed two (by decide : 0<1) a (L:=[]) (by simp [Good,Ordered]) (by simp)
      (by simpa [total] using l)
  rw [eq] at a test ⊢
  apply lowThreshold lo (Nat.odd_iff.mpr odd) a (L:=[]) (by simp [Good,Ordered])
    (by simp) (s:=6) test
  rw [←eq]
  simpa [total] using s

theorem hitEq (pos : 0<n) :
    Inline.Narrow.hit n (first n z A B) (second n z B)=verdict n z A B := by
  have : NeZero n := ⟨pos.ne'⟩
  unfold first verdict
  split
  next h =>
    rw [h,Bool.true_and,Inline.Narrow.hit,second,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,pass]
    simp [make,delta]
  next h => simp [h,Inline.Narrow.hit]

theorem fits (pos : 0<n) : first n z A B<n ∧ second n z B<n := by
  have : NeZero n := ⟨pos.ne'⟩
  refine ⟨?_,ZMod.val_lt _⟩
  unfold first
  split
  · exact ZMod.val_lt _
  exact pos

theorem issuePass {g h : ℕ} (hp : n.Prime) (all : ∀ r ∈ A++B, Valid n r)
    (big : 1 < mass (A++B)) (price : score n (mass (A++B))=true)
    (m : (g,h) ∈ good n (keys (A++B))) :
    verdict n (g+n*h) A B=true := by
  have lt := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp m).1).1).2
  obtain ⟨valid,ne⟩ := issued hp all m
  rw [verdict,make,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt lt,zero_add,Bool.and_eq_true,guardIff,unchanged,pass,decide_eq_true_eq]
  exact ⟨⟨⟨hp.two_le,big⟩,valid,price⟩,ne⟩

end BitRace.OrbitEnd.Multi.Fork

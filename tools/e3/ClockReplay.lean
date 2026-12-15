import tools.e3.ClockGate
namespace BitRace.Replay.Composite.ClockField
open BitRace.EF.Criterion Sweep LucasSweep Third
open BitRace.Frame (buf buf_val val val_cons parts)

open Clock ForceLoop
open LucasSweep (Codec)
set_option exponentiation.threshold 16384

/-- 选择字首位权最高，见证字段低位先读。 -/
def prefixOf : ℕ → ℕ → Bits
  | 0,_ => []
  | k+1,i => if i < 2^k then false::prefixOf k i else true::prefixOf k (i-2^k)

theorem selected (F : ℕ → Tree) (k i j : ℕ) (h : j < 2^k) (l : Bits) :
    (draw F k i).accept (prefixOf k j ++ l) = (F (i+j)).accept l ∧
    (draw F k i).time (prefixOf k j ++ l) = (F (i+j)).time l + k := by
  induction k generalizing i j with
  | zero => rw [show j=0 by simp at h;omega];exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [draw,prefixOf]
    rw [pow_succ] at h
    split
    next e =>
      obtain ⟨a,t⟩ := ih i j e
      simp only [List.cons_append,Tree.accept,Tree.time,a,t,add_assoc,and_self]
    next e =>
      obtain ⟨a,t⟩ := ih (i+2^k) (j-2^k) (by omega)
      rw [show i+2^k+(j-2^k)=i+j by omega] at a t
      simp only [List.cons_append,Tree.accept,Tree.time,a,t,add_assoc,and_self]

variable (d : Codec 16384) (n : ℕ)

theorem exact_gate (i : ℕ) (hi : i < 4096) (z : Bits) (hit : n ≡ 1 [MOD 2^363]) :
    ((trial d).tree n).accept (prefixOf 12 i ++ z) = true ↔
    z.length=n.size ∧ i<2972 ∧ test n z=true := by
  change (draw (branchTree d n) 12 0).accept _ = _ ↔ _
  rw [(selected (branchTree d n) 12 0 i hi z).1,zero_add,(branch_ok d n i hi).2.2,cut _ _ hit]

theorem gate_time (i : ℕ) (hi : i < 4096) (z : Bits) (big : 2097152 ≤ n.size) :
    ((trial d).tree n).time (prefixOf 12 i ++ z)+1 ≤ overhead n.size+pick i*Clock.step n.size ∧
    (z.length=n.size → ((trial d).tree n).cost (prefixOf 12 i ++ z) ≤
      overhead n.size+pick i*Clock.step n.size) := by
  have le := (limit i _ big hi).1
  have t := (branch_ok d n i hi).2.1 z
  have L (k j : ℕ) : (prefixOf k j).length=k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [prefixOf];split <;> rw [List.length_cons,ih]
  change (draw (branchTree d n) 12 0).time _+1 ≤ _ ∧ _
  unfold Tree.cost
  simp only [trial,List.length_append,L]
  rw [(selected (branchTree d n) 12 0 i hi z).2,zero_add]
  omega

theorem rejected (hit : n ≡ 1 [MOD 2^363]) {p : ℕ} (hp : p.Prime) (dv : p ∣ n)
    (bad : ¬ 2^363 ∣ p-1) (c : Bits) : ((trial d).tree n).accept c=false := by
  have odd : Odd n := Nat.odd_iff.mpr (hit.of_dvd (by decide +kernel : 2 ∣ 2^363))
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,z,_,hi,_,ok⟩ := Clock.extract (F:=branchTree d n) (k:=12) (i:=0) h
  rw [(branch_ok d n i hi).2.2,cut _ _ hit,test,decide_eq_true_eq] at ok
  exact bad (BitRace.Force.forced (s:=362) odd hp dv _ ok.2.2)

end BitRace.Replay.Composite.ClockField

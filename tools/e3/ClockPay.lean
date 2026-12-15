import tools.e3.ClockPrice
namespace BitRace.Replay.Composite.Clock
open Columns Finset

open ForceLoop

theorem random (F : ℕ → Tree) (B : ℚ) (k i : ℕ) :
    net B (draw F k i) = (∑ j ∈ range (2^k), net B (F (i+j))) / 2^k + 2*k := by
  induction k generalizing i with
  | zero => simp [draw]
  | succ k ih =>
    rw [draw,net,ih,ih,show (2:ℕ)^(k+1)=2^k+2^k by rw [pow_succ];ring,sum_range_add,
      pow_succ,Nat.cast_succ]
    simp only [add_assoc]
    ring

variable {Q : Type} (P : Core Q wide) (enc : Bits → Row wide)

def X (n : ℕ) := expect (trip n.size) (history P enc n)
def star (n : ℕ) := potential (history P enc n)
def average (t : Tree) := ∑ z ∈ t.leaves, weight z * t.cost z
theorem conservation (n : ℕ) :
    average (tree P enc n) + base n.size*(star P enc n - (tree P enc n).mass) ≤
      extra n.size + 5/3*X P enc n := by
  let m := 18*cols n.size
  let a := sweepTime wide (cols n.size)
  let B := base n.size
  have hp : 0 < m := by unfold m cols;omega
  have r : ready (history P enc n) (16*m-0) := by
    rw [show 16*m-0=288*cols n.size by unfold m;omega]
    exact observed _ _ _ _
  have h := transfer (a:=a) (m:=m) (B:=B) (by unfold B base; positivity) hp
    (ratio _) _ 0 r
  have e : mix B a m 0 (history P enc n) = fun i => net B (body P (rows enc n) i) := by
    funext i
    simp only [body,length,mix,Nat.not_lt_zero,ite_false,Nat.sub_zero,min_eq_left (Nat.zero_le _),
      zero_mul,Nat.cast_zero,zero_add]
    rfl
  rw [e,zero_mul,Nat.cast_zero,zero_add] at h
  have l : net B (tree P enc n) =
      avg (fun i => net B (body P (rows enc n) i)) + 24 + setup n.size := by
    rw [tree,delay,random,avg]
    simp only [zero_add,show (2:ℕ)^12=4096 from rfl]
    norm_num
  rw [balance] at l
  change average _ + B*(potential (history P enc n) - _) ≤ _ + 5/3*expect (a+2) (history P enc n)
  unfold average extra
  push_cast
  linarith only [l,h]

def Cheap (n : ℕ) :=
  extra n.size + X P enc n < 2/5*(n.size:ℚ)^2*star P enc n

theorem success (n : ℕ) (low : Cheap P enc n) :
    0 < (tree P enc n).mass ∧ average (tree P enc n) < base n.size*(tree P enc n).mass := by
  have h := conservation P enc n
  unfold Cheap at low
  unfold base at *
  have c := Nat.cast_nonneg (α:=ℚ) (extra n.size)
  have pay : average (tree P enc n) < 2*(n.size:ℚ)^2/3 * (tree P enc n).mass := by
    linarith only [low,h,c]
  have nn : 0 ≤ average (tree P enc n) := sum_nonneg fun z _ =>
    mul_nonneg (EF.weight_pos _).le (Nat.cast_nonneg _)
  exact ⟨pos_of_mul_pos_right (nn.trans_lt pay) (by positivity),pay⟩

theorem pays {n : ℕ} (big : 2097152 ≤ n.size) (low : Cheap P enc n) :
    (tree P enc n).Pays n.size := by
  obtain ⟨pos,pay⟩ := success P enc n low
  exact pay.trans (mul_lt_mul_of_pos_right (bounds big).2.2.2 pos)

theorem timed_pair [Fintype Q] :
    ∃ k, ∃ e : Addr (Place Q wide) ≃ Fin (k+1), e (active (plan P enc).start)=0 ∧
      (∀ n c u, BitRace.run k ((plan P enc).machine e).ver false n c u =
        if (tree P enc n).time c+1 ≤ u then some ((tree P enc n).accept c,[]) else none) ∧
      (∀ n z, z ∈ (tree P enc n).leaves → ∀ u, BitRace.run k ((plan P enc).machine e).gen true n z u =
        if (tree P enc n).cost z ≤ u then some ((tree P enc n).accept z,z) else none) ∧
      ∀ n : ℕ, 2097152 ≤ n.size → ∀ c, ((plan P enc).machine e).v n c < CM.V n.size := by
  obtain ⟨k,e,h⟩ := addresses (plan P enc).start
  refine ⟨k,e,h,(plan P enc).ver_fuel e h,fun n _ hz => (plan P enc).gen_fuel e h n hz,?_⟩
  intro n big c
  apply lt_of_le_of_lt (all_words P enc n c)
  have := (bounds big).2.2.1
  unfold extra at this
  omega

end BitRace.Replay.Composite.Clock

import RaceTurnSum

/-! 两种排程共用按栈计费的证明。直接总幂每两位只检查一次，分段幂按一位检查。 -/
namespace BitRace.PlusTrace.Turn
open Step Finset

variable {p u v : ℕ} [Fact p.Prime]

def twin (hb : 36≤p.size) (h8 : p%8=5) : Target (pair hb h8) where
  gain j := max (4*windows p.size-2*j) (2*j)
  cap := by
    intro j hj
    change j≤2*windows p.size at hj
    unfold windows at *;omega
  price := by
    intro i j hi hj
    change max (4*windows p.size-2*j) (2*j) ≤ max (p.size-2*j) (2*i)+2*(j-i)
    unfold windows;omega

theorem twin_total (hb : 36≤p.size) (h8 : p%8=5) :
    (twin hb h8).total = 12*windows p.size^2 := by
  let k := windows p.size
  let f := fun i => 2*max (4*k-2*(i+1)) (2*(i+1))
  change (∑ i ∈ range (2*k), f i)=12*k^2
  rw [two_mul k,sum_range_add,←sum_add_distrib]
  calc
    _ = ∑ _ ∈ range k, 12*k := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      unfold f;omega
    _ = _ := by rw [sum_const,card_range,smul_eq_mul];ring

def line (h : Solo.Split p u v) : Profile p where
  stop := 4*windows p.size
  exp := chain u v
  score _ j := p.size-j
  length := by unfold windows;omega
  cap := by intros;omega
  bound := by
    intro i j hij hj
    have he := Solo.split_ok h
    have hd := Solo.digits he
    have hp := (Fact.out : p.Prime).one_lt
    have hx : 0<u*v := by omega
    unfold windows at hj
    have inc : chain u v i < chain u v j := by
      induction j,hij using Nat.le_induction with
      | base => exact growth (Nat.pos_of_mul_pos_right hx) (Nat.pos_of_mul_pos_left hx) (by omega)
      | succ j hj' ih =>
        exact (ih (by omega)).trans
          (growth (Nat.pos_of_mul_pos_right hx) (Nat.pos_of_mul_pos_left hx) (by omega))
    apply direct inc
    apply (Step.ceiling u v j).trans
    rw [show 4=(2:ℕ)^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def single (h : Solo.Split p u v) : Target (line h) where
  gain j := 4*windows p.size-j
  cap := by unfold windows;intros;omega
  price := by
    intro i j hi hj
    change 4*windows p.size-j ≤ p.size-j+2*(j-i)
    unfold windows;omega

theorem single_total (h : Solo.Split p u v) :
    (single h).total = 4*windows p.size*(4*windows p.size-1) := by
  let n := 4*windows p.size
  change (∑ i ∈ range n, 2*(n-(i+1)))=n*(n-1)
  have he : (∑ i ∈ range n, 2*(n-(i+1))) + (∑ i ∈ range n, i)*2 = n*(n-1)*2 := by
    rw [sum_mul,←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range n, (n-1)*2 := by
        apply sum_congr rfl
        intro i hi;rw [mem_range] at hi;omega
      _ = _ := by rw [sum_const,card_range,smul_eq_mul];ring
  rw [sum_range_id_mul_two] at he
  omega

theorem single_le (h : Solo.Split p u v) : 12*windows p.size^2 ≤ (single h).total := by
  rw [single_total]
  cases windows p.size with
  | zero => decide
  | succ k =>
    rw [show 4*(k+1)-1=4*k+3 by omega]
    nlinarith

end BitRace.PlusTrace.Turn

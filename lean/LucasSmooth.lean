import LucasBlend

/-! 两种素支撑下的异常参数排除，不要求三部赋值有界。 -/
namespace LucasSmooth
open LucasQuart

theorem strip {z : ℤ} (h : ¬3 ∣ z) {m : ℤ} (r : ℕ) (v : z ∣ m*3^r) : z ∣ m := by
  have c : IsCoprime z 3 := by
    rcases (show z%3=1 ∨ z%3=2 by omega) with w|w
    · exact ⟨1,-(z/3),by omega⟩
    exact ⟨-1,z/3+1,by omega⟩
  exact c.pow_right.dvd_of_dvd_mul_left (by rwa [mul_comm] : z ∣ 3^r*m)

theorem unit3 {z : ℤ} (h : ¬3 ∣ z) {r : ℕ} (v : z ∣ 3^r) : z=1 ∨ z= -1 := by
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one (strip h r (by simpa using v)))

theorem unit2 {z : ℤ} (h : z%2=1) {i : ℕ} (v : z ∣ 2^i) : z=1 ∨ z= -1 := by
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one (oddDiv h i (by simpa using v)))

theorem index (k : ℤ) (i : ℕ) (h : 3 ∣ seq k i ∨ (2 ∣ k ∧ 2 ∣ seq k i)) :
    k ∣ seq k i := by
  have odd (j : ℕ) : ¬3 ∣ seq k (2*j+1) ∧ (2 ∣ k → ¬2 ∣ seq k (2*j+1)) := by
    have g : (seq k (2*j+1))%3 ≠ 0 ∧ (2 ∣ k → (seq k (2*j+1))%2 ≠ 0) := by
      induction j using Nat.twoStepInduction with
      | zero => norm_num [seq]
      | one =>
        simp only [seq,mul_one,add_zero]
        rw [Int.add_emod,Int.mul_emod]
        constructor
        · rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;> norm_num [e]
        · intro hk;rw [Int.add_emod,Int.mul_emod,show k%2=0 by omega];decide
      | more j ih _ =>
        let t := 2*j+1
        have f : seq k (2*(j+2)+1) =
            k*(k*k+2)*seq k (t+1)+(k*k+1)*seq k t := by
          rw [show 2*(j+2)+1=t+4 by unfold t;omega,seq,seq,seq]
          ring
        rw [f]
        change seq k t%3≠0 ∧ (2 ∣ k → seq k t%2≠0) at ih
        constructor
        · rw [Int.add_emod,Int.mul_emod,Int.mul_emod (k*k+1),Int.mul_emod k,
            Int.add_emod (k*k) 2,Int.add_emod (k*k) 1,Int.mul_emod k k]
          have s : seq k t%3=1 ∨ seq k t%3=2 := by omega
          rcases s with u|u <;> rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;>
            norm_num [e,u]
        · intro hk
          rw [Int.add_emod,Int.mul_emod,Int.mul_emod (k*k+1),Int.mul_emod k,
              Int.add_emod (k*k) 1,Int.mul_emod k k,show k%2=0 by omega,
              show seq k t%2=1 by have := ih.2 hk;omega]
          simp
    omega
  have even (j : ℕ) : k ∣ seq k (2*j) := by
    induction j with
    | zero => simp [seq]
    | succ j ih =>
      rw [Nat.mul_succ,seq]
      exact dvd_add (dvd_mul_right ..) ih
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
  · rw [e];exact even _
  rw [e] at h
  have := odd (i/2)
  omega

set_option maxHeartbeats 1200000 in
theorem forbid {H k d : ℤ} {i h r : ℕ}
    (big : 4≤H) (bad : H≠24) (four : 4 ∣ H)
    (hH : H=2^h*3^r) (lim : |k| * (H-1)≤H^2+1)
    (size : 3≤ |k|) (eight : k%2=0 → 8 ∣ k)
    (sqe : d^2= |1-k|) (factor : H=d*seq k i) : False := by
  have dv : seq k i ∣ H := ⟨d,by rw [factor,mul_comm]⟩
  have dd : d ∣ H := ⟨_,factor⟩
  have sm : |k|≤H+2 := by nlinarith
  have db : d^2≤H+3 := by rw [sqe];simp only [abs_eq_max_neg] at *;omega
  have dn : d≠1 ∧ d≠ -1 ∧ d≠0 := by
    simp only [abs_eq_max_neg] at *
    constructor
    · intro e;subst d;norm_num at sqe;omega
    constructor <;> intro e <;> subst d <;> norm_num at sqe <;> omega
  have odd : k%2=1 → seq k i%2=1 := by
    intro ko
    by_contra! a
    have w := (thirds k ko i (by omega)).trans dv
    have u : (k^2+1)%4=2 := by
      obtain ⟨t,hk⟩ : ∃ t : ℤ,k=2*t+1 := ⟨k/2,by omega⟩
      rw [hk,show (2*t+1)^2+1=4*(t*t+t)+2 by ring];omega
    let z := (k^2+1)/2
    have o : z%2=1 := by unfold z;omega
    have t : z ∣ H := dvd_trans (show z ∣ k^2+1 from ⟨2,by unfold z;omega⟩) w
    rw [hH,mul_comm] at t
    have nz : ¬3 ∣ z := by
      have g : (k^2+1)%3≠0 := by
        rw [Int.add_emod,sq,Int.mul_emod]
        rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;> norm_num [e]
      unfold z;omega
    have v := unit3 nz (oddDiv o h t)
    unfold z at v
    have : 9≤k^2 := by nlinarith [sq_abs k]
    omega
  have ks : k ∣ H := by
    refine dvd_trans (index k i ?_) dv
    by_cases a : seq k i%2=0
    · right;have := odd;omega
    left
    by_contra j
    rw [hH] at dv
    have w := unit2 (by omega) (strip j r dv)
    rcases w with e|e <;> rw [e] at factor <;> nlinarith
  have dc : 3 ∣ d → ¬3 ∣ k := by
    intro g j
    have e : 3 ∣ d^2 := dvd_pow g (by decide)
    rw [sqe] at e
    simp only [abs_eq_max_neg] at e;omega
  by_cases ke : k%2=0
  · have a := eight ke
    have s : d^2=1-k := by
      have t : d^2%4=0 ∨ d^2%4=1 := by
        rw [sq,Int.mul_emod]
        rcases (show d%4=0 ∨ d%4=1 ∨ d%4=2 ∨ d%4=3 by omega) with e|e|e|e <;> norm_num [e]
      rw [abs_eq_max_neg] at sqe;omega
    have o : d%2=1 := by
      have m := congrArg (fun n : ℤ => n%2) s
      rw [sq,Int.mul_emod] at m
      by_contra! w;rw [show d%2=0 by omega] at m;omega
    have dt : 3 ∣ d := by
      by_contra v
      rw [hH] at dd
      have := unit2 o (strip v r dd)
      omega
    rw [hH] at ks
    have p := strip (dc dt) r ks
    obtain ⟨l,el⟩ : ∃ l : ℤ,d=2*l+1 := ⟨d/2,by omega⟩
    have m : k= -4*l*(l+1) := by rw [el] at s;nlinarith
    have v : l=1 ∨ l= -2 := by
      by_cases v : l%2=1
      · have := unit2 v (dvd_trans (show l ∣ k from ⟨-4*(l+1),by rw [m];ring⟩) p)
        omega
      have := unit2 (show (l+1)%2=1 by omega) (dvd_trans (show l+1 ∣ k from ⟨-4*l,by rw [m];ring⟩) p)
      omega
    have dk : k= -8 ∧ (d=3 ∨ d= -3) := by rcases v with e|e <;> subst l <;> norm_num at * <;> omega
    obtain ⟨rfl,u⟩ := dk
    have nz : ¬3 ∣ seq (-8) i := by
      intro z
      let rec aux (j : ℕ) (x : 3 ∣ seq (-8) j) : 11 ∣ seq (-8) j := by
        match j with
        | 0 => simp [seq]
        | 1 | 2 | 3 => norm_num [seq] at x
        | j+4 =>
          have e : seq (-8) (j+4)= -528*seq (-8) (j+1)+65*seq (-8) j := by
            rw [seq,seq,seq];ring
          rw [e] at x ⊢
          have := aux j (by omega)
          omega
      have v := (aux i z).trans dv
      rw [hH] at v
      have := unit2 (by decide : (11:ℤ)%2=1) (strip (by decide) r v)
      omega
    rw [hH] at dv
    have p2 := strip nz r dv
    have n16 : ¬16 ∣ seq (-8) i := by
      intro g
      have := unit2 (by decide : (11:ℤ)%2=1) ((fourth i g).trans p2)
      omega
    have ed : 8 ∣ seq (-8) i := by
      have s := index (-8) i (Or.inr ⟨by decide,by rcases u with q|q <;> rw [q] at factor <;> omega⟩)
      exact (neg_dvd.mp s)
    obtain ⟨b,e⟩ := ed
    have w := unit2 (show b%2=1 by omega) (dvd_trans (show b ∣ seq (-8) i from ⟨8,by omega⟩) p2)
    rcases u with q|q <;> rw [q] at factor <;> omega
  have ko : k%2=1 := by omega
  rw [hH,mul_comm] at ks
  have p3 := oddDiv ko h ks
  have kt : 3 ∣ k := by by_contra g;have := unit3 g p3;rw [abs_eq_max_neg] at size;omega
  have s : d^2=1-k := by
    have t : d^2%3=0 ∨ d^2%3=1 := by
      rw [sq,Int.mul_emod]
      rcases (show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega) with e|e|e <;> norm_num [e]
    rw [abs_eq_max_neg] at sqe;omega
  have w : 4 ∣ d := by
    have t := odd (by omega)
    rw [factor] at four
    have v := congrArg (fun n : ℤ => n%4) (show d*seq k i=4*(d*seq k i/4) by omega)
    rw [Int.mul_emod] at v
    rcases (show seq k i%4=1 ∨ seq k i%4=3 by omega) with e|e <;> rw [e] at v <;> omega
  have m : k=(1-d)*(1+d) := by nlinarith
  by_cases a : 3 ∣ 1-d
  · have := unit3 (show ¬3 ∣ 1+d by omega) (dvd_trans (show 1+d ∣ k from ⟨1-d,by rw [m,mul_comm]⟩) p3)
    omega
  have := unit3 a (dvd_trans (show 1-d ∣ k from ⟨1+d,m⟩) p3)
  omega

end LucasSmooth

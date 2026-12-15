import tools.e3.LiftKRoot
namespace BitRace.LiftK
set_option maxHeartbeats 2000000
variable {P k r l t : ℤ}

def A (u r : ℤ) := u+r*(r-1)
def c (u r : ℤ) := u-r^2
def b (u v r : ℤ) := r*A u r-v
def w (P u r : ℤ) := -1-r+P*(A u r-c u r)
def alpha (P u v r : ℤ) := r*(w P u r*c u r+2*A u r-P*b u v r)
def beta (P u v T r : ℤ) := r*w P u r*b u v r-T
def elim (P u v T r : ℤ) :=
  beta P u v T r^2+c u r*alpha P u v r*beta P u v T r-b u v r*alpha P u v r^2

theorem constant (P u v T : ℤ) : elim P u v T 0=T^2 := by
  simp [elim,alpha,beta]

theorem rootOf {u v T : ℤ} (f : u=low k r l) (g : v=high k r l)
    (h : T=rest P k r l) :
    elim P u v T r=0 ∧ k^2=c u r*k+b u v r ∧ l=A u r-k := by
  have quad : k^2=c u r*k+b u v r := by rw [f,g];unfold c b A low high;ring
  have lin : beta P u v T r= -alpha P u v r*k := by
    rw [f,g,h];unfold beta alpha w b c A rest low high;ring
  refine ⟨?_,quad,?_⟩
  · unfold elim;rw [lin];linear_combination (alpha P u v r)^2*quad
  · rw [f];unfold A low;ring

theorem positive (pp : 1≤P) (kp : 1≤k) (lp : 1≤l) (rp : 1≤r) (small : r<P) :
    0<rest P k r l := by
  have u : 0<k^2*r*(1-r+P*l) :=
    mul_pos (by positivity) (by linarith [le_mul_of_one_le_right (by omega : 0≤P) lp])
  unfold rest
  linarith only [u,show 0<2*k*r*l by positivity]
end BitRace.LiftK

import SpBarrier

namespace BitRace.Ec
variable {R : Type*} [CommRing R]

def dx (x z : R) := x*(x-8*z)^3
def dz (x z : R) := 64*z*(x+z)^3
def lx (x z : R) := -(x+4*z)^3
def lz (x z : R) := 27*x^2*z

theorem plusD (x z : R) : dx x z + dz x z = (x^2+20*x*z-8*z^2)^2 := by
  unfold dx dz
  ring

theorem plusL (x z : R) : lx x z + lz x z = -(x-8*z)^2*(x+z) := by
  unfold lx lz
  ring

theorem compact (x z : R) :
    (9*x*(x-8*z)-7*(x-8*z)^2+432*z^2)^2-4*dx x z=4*dz x z := by
  unfold dx dz
  ring

theorem twist (u : R) :
    (u*(u+1)^2)^2=(u*(u+1))^3+u^2*(u+1)^3 ∧
    (u*(u+1))^3=u*(u^2*(u+1)^3) := by constructor <;> ring

theorem ends : dx (8:R) 1=0 ∧ lx (8:R) 1= -lz 8 (1:R) ∧
    dz (-1:R) 1=0 ∧ lz (0:R) 1=0 := by
  unfold dx dz lx lz
  norm_num

theorem seven (u : R) : dx u 1-u*dz u 1= -9*u*(u+4)*(7*u^2-4*u+16) := by
  unfold dx dz
  ring

theorem psi (u : R) :
    27*u*(u+4)^3*(32*(u+1)^2*(u^2+20*u-8)-27*u*(u+4)^3)-
    128*(u+1)^2*(u^2+20*u-8)^3 =
    (7*u^2-4*u+16)*(u^6+564*u^5-5808*u^4-123136*u^3-189696*u^2-49152*u+4096) := by
  ring

set_option maxHeartbeats 1600000 in
theorem commute (x z : R) :
    dx (lx x z) (lz x z) * lz (dx x z) (dz x z) =
    dz (lx x z) (lz x z) * lx (dx x z) (dz x z) := by
  unfold dx dz lx lz
  ring

end BitRace.Ec

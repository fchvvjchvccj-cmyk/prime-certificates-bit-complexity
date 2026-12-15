import LucasRayPrime
import LucasRayBlock

/-! 倍增求迹和自动选因子样例。用短返回证明长链约化，不在内核中展开长递推。 -/
namespace LucasRayAuto
open BitRace.Hidden LucasRayPrime LucasRayJump LucasBlend
variable {R : Type} [CommRing R]

def fast (x : R) : ℕ → ℕ → R × R
  | 0, _ => (2,x)
  | k+1, a =>
    let (u,v) := fast x k (a/2)
    if a%2=0 then (u^2-2,u*v-x) else (u*v-x,v^2-2)

theorem fast_eq (x : R) (k a : ℕ) (h : a < 2^k) :
    fast x k a=(D x a,D x (a+1)) := by
  have even (i : ℕ) : D x (2*i)=(D x i)^2-2 := by
    have l := stride x 0 i
    simp only [zero_add,show D x 0 = 2 by rfl] at l
    linear_combination l
  have odd (i : ℕ) : D x (2*i+1)=D x i*D x (i+1)-x := by
    have l := stride x 1 i
    rw [add_comm 1 (2*i),add_comm 1 i,show D x 1=x by rfl] at l
    linear_combination l
  induction k generalizing a with
  | zero =>
    have t : a=0 := by simpa using h
    rw [t];rfl
  | succ k ih =>
    rw [pow_succ] at h
    rw [fast,ih _ (by omega)]
    dsimp only
    split
    · rw [←even,←odd,show 2*(a/2)=a by omega]
    · rw [←odd,←even,show 2*(a/2)+1=a by omega,show 2*(a/2+1)=a+1 by omega]

set_option exponentiation.threshold 2048

def M : ℕ := 41*43*47*53*59*61*67*71
def P : ℕ := 6*145*M*5^410-1
def X : ZMod P := (fast 4 1024 (6*145*5^410)).1
def start : ZMod P := (fast 4 64 (6*145*M)).1

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

theorem prime1008 : Nat.Prime P := by
  apply certify (k:=409) (by decide) (by decide) (by decide) start
  · decide +kernel
  · decide +kernel

theorem input : X=D (4:ZMod P) (6*145*5^410) := by
  rw [X,fast_eq _ _ _ (by decide)]

theorem actual : cycle X M := by
  have eq : fast X 48 M=(2,X) := by decide +kernel
  rw [fast_eq _ _ _ (by decide),Prod.mk.injEq] at eq
  exact eq

theorem endpoint (d : ℕ) : D X (36^d)=D X (36^d%M) := reduce actual _

end LucasRayAuto

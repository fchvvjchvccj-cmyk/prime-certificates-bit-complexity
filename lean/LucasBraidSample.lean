import LucasBraidEnd
namespace LucasBraid
open BitRace.Hidden LucasTwoGate

def net (k c a : ℕ) {n : ℕ} (X Y : ZMod n) :=
  gate k (D X c) (D Y a)=0 ∧ guard (front k (D X c))≠0

theorem pass {n k a c : ℕ} (gt : 1<n) (div : width k ∣ n+1) (cut : Exclude n k)
    (X Y : ZMod n) (ok : net k c a X Y) : n.Prime :=
  sound gt div cut (D X c) (D Y a) ok.1 ok.2

theorem ladders {R : Type} [CommRing R] (T : R) (i r : ℕ) :
    timesD (timesD T 7 i) 7 r=timesD T 7 (i+r) := LucasSparseSelect.join T i r

variable {E : Type} [Field E] {x u : E}

theorem collapse (unit : x*u=1) (i k c : ℕ) :
    front k (D (timesD (x+u) 7 i) c)=D (timesD (x+u) 7 (i+k)) (8*c) := by
  have a (t : ℕ) : x^(7^t)*u^(7^t)=1 := by rw [←mul_pow,unit,one_pow]
  have b : (x^(7^i))^c*(u^(7^i))^c=1 := by rw [←mul_pow,a,one_pow]
  rw [evalTimes unit,evalTimes unit,traceD (a i),bridge b,traceD (a (i+k))]
  simp only [←pow_mul,pow_add]
  have h : 7^i*c*(8*7^k)=7^i*7^k*(8*c) := by ring
  rw [h]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem sample : Nat.Prime 17310213343266618525358315567 := by
  apply pass (k:=8) (a:=48) (c:=197) (by decide) (by decide)
    (original LucasSparsePower.three (by decide) (by decide))
    6334658314611775855275412769 12970023522427236756982841314
  unfold net
  constructor <;> decide +kernel
end LucasBraid

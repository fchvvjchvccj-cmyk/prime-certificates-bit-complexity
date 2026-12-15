import LucasBraidSample

/-! 先在特征零通用元上作交换，再特化到可能含幂零元的模环。 -/
namespace LucasBraid
open LucasTwoGate BitRace.Hidden LucasDelta LucasDeltaFast
variable {R S : Type} [CommRing R] [CommRing S] {n k : ℕ}

theorem mapFront (g : R →+* S) (x : R) (k : ℕ) :
    g (front k x)=front k (g x) := by rw [front,mapTimes,mapTimes,front]

theorem commute (t : R) (i k c : ℕ) :
    front k (D (timesD t 7 i) c)=D (timesD t 7 (i+k)) (8*c) := by
  let B := Polynomial ℤ
  let F := FractionRing B
  let E := AlgebraicClosure F
  let g := (algebraMap F E).comp (algebraMap B F)
  have inj : Function.Injective g := (algebraMap F E).injective.comp (IsFractionRing.injective B F)
  let X : B := Polynomial.X
  have eq : front k (D (timesD X 7 i) c)=D (timesD X 7 (i+k)) (8*c) := by
    apply inj
    rw [mapFront,mapD,mapD,mapTimes,mapTimes]
    obtain ⟨x,u,a,hx⟩ := roots (by norm_num : (2:E)≠0) (g X)
    rw [hx,collapse a]
  have r := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) eq
  rw [mapFront,mapD,mapD,mapTimes,mapTimes] at r
  simpa [X,Polynomial.eval₂RingHom] using r

theorem replay {i k r c a n : ℕ} (gt : 1<n) (div : width k ∣ n+1)
    (cut : Exclude n k) (t : ZMod n)
    (ok : six (D (timesD t 7 (i+k)) (8*c)) (-(D (timesD t 7 (r+k)) (8*a)))=0)
    (vis : guard (D (timesD t 7 (i+k)) (8*c))≠0) :
    net k c a (timesD t 7 i) (timesD t 7 r) ∧ n.Prime := by
  have h : net k c a (timesD t 7 i) (timesD t 7 r) := by
    unfold net gate;rw [commute,commute];exact ⟨ok,vis⟩
  exact ⟨h,pass gt div cut _ _ h⟩

end LucasBraid

import tools.e3.SyncGate
namespace BitRace.Sync
open Finset

theorem smallCast {q a b : ℕ} (ha : a<q) (hb : b<q)
    (e : (a:ZMod q)=b) : a=b := by
  have := congrArg ZMod.val e
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

theorem products {ι : Type} {q : ℕ} (s : Finset ι) (f : ι → ℕ)
    (unique : Function.Injective f) (small : ∀ i ∈ s, f i < q)
    (H : Finset (ZMod q)) (inside : ∀ i ∈ s, (f i : ZMod q) ∈ H) :
    s.card ≤ H.card := by
  apply card_le_card_of_injOn (fun i => (f i : ZMod q)) inside
  intro i hi j hj h
  exact unique (smallCast (small i hi) (small j hj) h)

theorem cross (a b c d : ℤ) :
    (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring

theorem noCollision {a b c d q : ℤ}
    (size : (a^2+b^2)*(c^2+d^2)<q^2) (dv : q ∣ a*d-b*c) :
    a*d=b*c := by
  obtain ⟨r,h⟩ := dv
  rw [← cross a b c d,h,mul_pow] at size
  by_cases z : r=0
  · rw [z,mul_zero] at h
    exact sub_eq_zero.mp h
  have hr : 1≤r^2 := by rcases lt_or_gt_of_ne z with l|l <;> nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg q),sq_nonneg (a*c+b*d)]

theorem splitImpossible {d e q L t : ℕ}
    (upper : d*e≤2*(q-1)) (small : q<2*L)
    (left : t≤d) (right : t≤e) (bound : 4*L≤t^2) : False := by
  rw [sq] at bound
  have := Nat.mul_le_mul left right
  omega

theorem squareImpossible {h q b : ℕ}
    (localSize : h≤q-1) (low : b≤h) (large : q≤b) (pos : 1<q) : False := by omega

/-- 只有一个公共投影值，核中每个局部坐标分别计费。 -/
theorem pack {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : α → γ) (sep : ∀ i j, f i=f j → g i=g j → i=j) :
    Fintype.card α ≤ Fintype.card β * Fintype.card γ := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective (fun i => (f i,g i))
    (fun {i j} h => sep i j (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem capacity {n p h count : ℕ} (lo : count≤h)
    (upper : h*(p-1)^3≤p*n) (strict : p*n<count*(p-1)^3) : False :=
  (not_lt_of_ge ((Nat.mul_le_mul_right _ lo).trans upper)) strict

theorem triple {f x y z : ℕ} (c : x.Coprime y) (d : (x*y).Coprime z)
    (a : x ∣ f) (b : y ∣ f) (e : z ∣ f) : x*y*z ∣ f :=
  d.mul_dvd_of_dvd_of_dvd (c.mul_dvd_of_dvd_of_dvd a b) e

theorem evalTerm {q z x m : ℤ} (a : q ∣ m) (b : q ∣ x-z) (h j : ℕ) :
    q^h ∣ m^(h-j)*(x-z)^j := by
  have v := mul_dvd_mul (pow_dvd_pow_of_dvd a (h-j)) (pow_dvd_pow_of_dvd b j)
  rw [← pow_add] at v
  exact (pow_dvd_pow q (show h≤h-j+j by omega)).trans v

theorem discr (a k : ℚ) :
    (1-a+2*a*k)^2-4*a*((1+k^2)*(1-a)+k^2)=
    (1-a)*(1-5*a+4*a*k-8*a*k^2) := by ring

theorem lower (a k t : ℚ) (h : 1<4*(1+k^2)*a) :
    0<a-t+(1+k^2)*t^2 := by
  have z := sq_nonneg (2*(1+k^2)*t-1)
  have u : 0<4*(1+k^2)*(a-t+(1+k^2)*t^2) := by linarith
  exact pos_of_mul_pos_right u (by positivity)

theorem first (u v : ℚ) :
    112750*(4269-3280*u-3116*v-2778/5)+1367268*(-4620+4961*u+5412*v-7337/5)+
    2292884*(3996-2797*u-3074*v-2742/5)>0 := by linarith

end BitRace.Sync

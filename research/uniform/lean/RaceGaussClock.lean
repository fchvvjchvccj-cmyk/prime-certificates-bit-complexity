import RaceGaussSymbol
import RaceCoupledClock

/-! 同一时钟内的可靠性接口和每趟至多 56 层时的具体障碍。 -/
namespace BitRace.Gauss
open Replay.Composite Replay.Composite.Clock Replay.Composite.ForceLoop

def Evidence (n : ℕ) := ∃ (s k : ℕ) (h : ℤ) (a b c : ZMod n),
  1<n ∧ n%2=1 ∧ ¬7 ∣ n ∧ 2^(s+1)*7^(k+1) ∣ n+1 ∧ Pass s k (word a b c) ∧
  0≤h ∧ (h≤2^(s+1)-1 ∨ h^2≤7^(k+1)) ∧ Clear n (2^(s+1)) (7^(k+1)) h

theorem valid {n : ℕ} (u : Evidence n) : n.Prime := by
  obtain ⟨_,_,_,a,b,c,g,o,e,f,v,p,y,t⟩ := u
  exact sound g o e f a b c v p y t

variable {Q : Type} (P : Core Q wide) (enc : Bits → Columns.Row wide)

theorem reduce [Fintype Q] {b₀ : ℕ} (big : 2097152≤b₀)
    (branch : ∀ n z, natural (history P enc n) z=true → Evidence n ∨ n.Prime)
    (smallP : ∀ p : ℕ, p.Prime → p.size < b₀ →
      ∃ z, natural (history P enc p) z=true ∧ z.length≤288*cols p.size)
    (low : ∀ p : ℕ, p.Prime → b₀≤p.size → Cheap P enc p) : D3.Frozen :=
  Clock.reduce P enc big (fun n z e => (branch n z e).elim valid id) smallP low

theorem required {n : ℕ} (low : Cheap P enc n) :
    ∃ z, natural (history P enc n) z=true ∧ 90*z.length<n.size :=
  (Coupled.necessary P enc low).2

theorem collision {n : ℕ} (big : 2097152≤n.size) {z : Bits}
    (hz : (tree P enc n).accept z=true)
    {K : Type} [Field K] {a b c : K}
    (route : ∀ w, natural (history P enc n) w=true → w.length≤288*cols n.size →
      ∃ e : ℕ, 0<e ∧ e≤14*2^(40*w.length) ∧ a^e=1 ∧ b^e=1 ∧ c^e=1) :
    ∃ i j : Box (2^(n.size*24/100)), i≠j ∧ point a b c i=point a b c j := by
  obtain ⟨w,r,_,l⟩ := accepted P enc hz
  obtain ⟨e,p,h,u,v,t⟩ := route w r l
  apply collide p _ u v t
  apply h.trans_lt
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 14<2^4) (by positivity))
  rw [←pow_add,←pow_mul]
  unfold cols at l
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem literal {n m d : ℕ} (big : 2097152≤n.size) {z : Bits}
    (hz : (tree P enc n).accept z=true)
    (eq : n+1=14*(m*d))
    (route : ∀ w, natural (history P enc n) w=true → m*d≤2^(56*w.length)) :
    False := by
  obtain ⟨w,r,_,l⟩ := accepted P enc hz
  have ub := Nat.mul_le_mul_left 14 (route w r)
  have lim : 14*2^(56*w.length) ≤ 2^(n.size-1) := by
    apply (Nat.mul_le_mul_right _ (by decide : 14≤2^4)).trans
    rw [←pow_add]
    unfold cols at l
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := Nat.lt_size.mp (by omega : n.size-1<n.size)
  omega

end BitRace.Gauss

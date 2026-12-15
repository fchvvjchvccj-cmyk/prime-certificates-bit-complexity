import RaceHexShrink
import RaceCoupledTail

/-! 一组真实的局部单位、同方向、三项关系、短降阶到确定性六余类终检。 -/
namespace BitRace.Hex
open LatticeEnd
variable {n M q : ℕ}

structure Data (n M : ℕ) where
  a : V
  b : V
  c : V
  u : V
  v : V
  bot : con M=b+mix a u
  step : rel n=c+mix a v
  D : ℕ → V
  modD : ∀ l : ℕ, l.Prime → l ∣ M → (M:ℤ) ∣ (M/l:ℕ)-ev n (D l)

structure View (n M q : ℕ) (d : Data n M) where
  G : Type
  [grp : CommGroup G]
  σ : G →* G
  k : ℕ
  Y : Fin k → G
  j : Fin 6
  cyc : ∀ i, (σ : G → G)^[6] (Y i)=Y i
  shared : ∀ i, Y i^q=(σ : G → G)^[j.val] (Y i)
  tests : ∀ i, act σ (Y i) d.a=1 ∧ act σ (Y i) d.b=1 ∧ act σ (Y i) d.c=1
  supply : ∀ l : ℕ, l.Prime → l ∣ M → ∃ i, act σ (Y i) (d.D l)≠1

attribute [instance] View.grp

theorem six {d : Data n M} (m : 0<M) (w : View n M q d) : InSix n M q := by
  have h i := three w.σ (w.Y i) (w.cyc i) (w.tests i).1 (w.tests i).2.1
    (w.tests i).2.2 d.u d.v d.bot d.step
  refine ⟨w.j,w.j.isLt,aligned w.Y w.σ (fun i => (h i).1) ?_ m
    (fun i => (h i).2) w.shared⟩
  intro l pr dv
  obtain ⟨i,r⟩ := w.supply l pr dv
  exact ⟨i,by rwa [←drop (h i).2 (h i).1 (d.modD l pr dv)]⟩

structure Seal (n : ℕ) where
  M : ℕ
  m : 0<M
  gt : 1<n
  cp : n.Coprime M
  period : n^6 ≡ 1 [MOD M]
  data : Data n M
  localQ : ∀ q : ℕ, q.Prime → q ∣ n → View n M q data
  s : ℕ
  h : ℕ
  b : ℕ
  J : ℕ
  bits : n<2^b
  pos : 0<h
  cover : b≤J*h
  pack : ∀ i : ℕ, i<6 → ∀ j<J, j*h<b → Packet n M s b h j (n^i%M)

theorem divisor (z : Seal n) (x : ℕ) (d : x ∣ n) : InSix n z.M x :=
  all z.gt z.period (fun p hp dv => six z.m (z.localQ p hp dv)) x d

theorem prime (z : Seal n) : n.Prime := by
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd z.gt.ne'
  exact finish z.bits z.cp z.pos z.cover z.pack z.gt ⟨p,pr,d,divisor z p d⟩

open Replay.Composite Replay.Composite.Clock Replay.Composite.ForceLoop in
theorem clock {Q : Type} [Fintype Q] (P : Core Q wide) (enc : Seeded.Codec)
    {b₀ : ℕ} (big : 2097152≤b₀)
    (run : ∀ n z, ((Seeded.plan P enc (fun _ => true)).tree n).accept z=true →
      Nonempty (Seal n) ∨ n.Prime)
    (small : ∀ p : ℕ, p.Prime → p.size<b₀ →
      ∃ z, ((Seeded.plan P enc (fun _ => true)).tree p).accept z=true)
    (low : ∀ p : ℕ, p.Prime → b₀≤p.size → Seeded.Cheap P enc (fun _ => true) p) :
    D3.Frozen :=
  Seeded.sufficient P enc (fun _ => true) big
    (fun n z h => (run n z h).elim (fun u => u.elim prime) id) small low

end BitRace.Hex

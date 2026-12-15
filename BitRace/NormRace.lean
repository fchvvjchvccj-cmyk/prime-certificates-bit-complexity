import BitRace.Replay.LocalForce
import BitRace.Replay.LocalPair

/-! Factor-free local identities can be combined through their
least common multiple. Use the same bounded-degree global test. -/
namespace BitRace.LocalNorm
open Finset DigitClass
variable {S : Finset ℕ} {f : ℕ → Polynomial ℤ} {n F : ℕ}

def Family (n : ℕ) (S : Finset ℕ) (f : ℕ → Polynomial ℤ) :=
  ∀ h ∈ S, Pass n h (f h)

theorem Family.uniform (h : Family n S f) :
    ShortSeeds.Fourth.Common n (S.lcm id) := by
  intro p hp dv
  exact Finset.lcm_dvd (fun r hr => local_order hp dv (h r hr))

theorem small_family (hp : n.Prime) (pos : ∀ h ∈ S, 0 < h) (div : S.lcm id ∣ n-1) :
    ∃ f, Family n S f ∧ ∀ h ∈ S, ∃ a b : ℤ,
      a.natAbs ≤ n.sqrt ∧ b.natAbs ≤ n.sqrt ∧ f h = affine a b := by
  have entry (h : ℕ) : ∃ w, h ∈ S → Pass n h w ∧
      ∃ a b : ℤ, a.natAbs ≤ n.sqrt ∧ b.natAbs ≤ n.sqrt ∧ w = affine a b := by
    by_cases mem : h ∈ S
    · obtain ⟨a,b,x,y,ok⟩ := affine_exists hp (pos h mem)
        ((Finset.lcm_dvd_iff.mp div) h mem)
      exact ⟨affine a b,fun _ => ⟨ok,a,b,x,y,rfl⟩⟩
    exact ⟨0,fun hit => (mem hit).elim⟩
  choose w hw using entry
  exact ⟨w,fun h mem => (hw h mem).1,fun h mem => (hw h mem).2⟩

def Check (n : ℕ) (S : Finset ℕ) (f : ℕ → Polynomial ℤ) :=
  2 ≤ n ∧ Family n S f ∧ Lifting.Check n (S.lcm id)

def Found (n : ℕ) := ∃ S f, Check n S f

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨S,f,two,loc,global⟩ := h
  exact global.prime two loc.uniform

theorem complete (hp : n.Prime) (pos : ∀ h ∈ S, 0 < h)
    (div : S.lcm id ∣ n-1) (big : sizeGate n ≤ S.lcm id) :
    ∃ f, Check n S f := by
  obtain ⟨f,ok,_⟩ := small_family hp pos div
  exact ⟨f,hp.two_le,ok,Lifting.direct hp div big⟩

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  refine ⟨{n-1},complete hp ?_ ?_ ?_⟩
  · intro h mem
    rw [mem_singleton.mp mem]
    have := hp.one_lt
    omega
  · simp
  · simpa using (eligible hb).2

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.LocalNorm

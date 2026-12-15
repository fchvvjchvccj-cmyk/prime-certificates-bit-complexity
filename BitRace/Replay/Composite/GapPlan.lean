import BitRace.Replay.Composite.GapPass
import BitRace.Replay.Composite.WideGap

/-! 从空栈经二幂除法，接入动态间距筛及任意未命中后端。 -/
namespace BitRace.Replay.Composite.GapCheck

open Radix Radix.Pre Columns BitRace.Replay.Composite.Dyadic
open Classical
noncomputable section

variable {A V : Type} {K n k : ℕ} {W : Screen.Filter A}

def stop (n : ℕ) := Hit n (factor n) ((n-1)/factor n)
def fee (K n : ℕ) := 36*height K n.size+2

theorem safe (ho : n%2 = 1) (hp : n.Prime) : ¬ stop n := by
  obtain ⟨_,_,_,r,u,hf,he⟩ := Dyadic.spec ho hp.one_lt
  have hf' : 1 < factor n := by rw [hf]; exact one_lt_pow₀ (by decide) (by omega)
  have eq : n = factor n*((n-1)/factor n)+1 := by
    have hh : n-1 = factor n*(2*u+1) := by omega
    rw [hh,Nat.mul_div_cancel_left _ (by omega)]
    exact he
  exact fun h => sound hp.one_lt hf' eq h hp

theorem short (hK : 13764 ≤ K) (hb : 2*K ≤ n.size) :
    setup K n + work K n + fee K n + 3 < CM.V n.size := by
  have h := (bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : 12*(setup K n + fee K n + 3) ≤ 7*n.size^2 := by
    have hs : setup K n + fee K n + 3 ≤ 128*n.size := by unfold setup fee height; omega
    nlinarith [show 27528 ≤ n.size by omega]
  have := Pre.budget hK hb n (factor n) ht
  unfold work
  omega

structure Tail (K : ℕ) (W : Screen.Filter A) (V : Type) where
  L : V → Cmd V
  q : V
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → hit n = false → ¬ stop n →
    Runs L q [] (packet (height K n.size) n (factor n) ((n-1)/factor n)) [] (tree n)

variable [NeZero K] [Fintype V] (B : Tail K W V)

def attach : Backend K W (State V) where
  L := code B.L B.q
  q := entry V
  tree n := pad (fee K n) (if stop n then .halt false else B.tree n)
  runs n ho hw hm := by
    have hn : 1 < n := by simp [blocked] at hw; omega
    obtain ⟨hf,hl,_⟩ := Dyadic.spec ho hn
    have h := (Pre.valid (NeZero.pos K) hf hl).1
    exact pass h (hl.trans h) ((Nat.div_le_self _ _).trans_lt (by omega)) (B.runs n ho hw hm)

variable (e : Addr (Core K A (State V) ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem clock (ho : n%2 = 1) (hw : blocked W n = false) (hm : hit n = false) (c : Bits) :
    ((plan (attach B)).plan.machine e).v n c =
      setup K n + work K n + fee K n + 2 + (if stop n then 1 else (B.tree n).time c) := by
  rw [Dyadic.clock (attach B) e ho,hw,hm]
  simp only [Bool.false_eq_true,↓reduceIte,attach,time]
  split
  · rw [Tree.time]; omega
  · omega

theorem reject (ho : n%2 = 1) (hK : 13764 ≤ K) (hb : 2*K ≤ n.size)
    (h : stop n) (c : Bits) :
    ((plan (attach B)).plan.machine e).ans n c = (false,[]) ∧
    ((plan (attach B)).plan.machine e).v n c < CM.V n.size := by
  by_cases early : (blocked W n || hit n) = true
  · exact caught (attach B) e ho hK hb early c
  have ⟨hw,hm⟩ : blocked W n = false ∧ hit n = false := by simpa using early
  have ha (i : ℕ) : (pad i (.halt false)).accept c = false := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  rw [Dyadic.accept (attach B) e ho,ite_eq_right early,clock B e ho hw hm,ite_eq_left h]
  simp only [attach,h,↓reduceIte,ha]
  exact ⟨trivial,short hK hb⟩

theorem prime_credit (ho : n%2 = 1) (hp : n.Prime) (R : ℚ) :
    ((plan (attach B)).wrapped n).credit R =
      (B.tree n).credit R - (setup K n + work K n + fee K n + 1 : ℚ) := by
  have hc (i : ℕ) (t : Tree) : (pad i t).credit R = t.credit R - i := by
    induction i with
    | zero => simp [pad]
    | succ i ih =>
      rw [pad,Function.iterate_succ_apply',Tree.credit]
      unfold pad at ih
      rw [ih]
      push_cast
      ring
  rw [Dyadic.prime_credit (attach B) ho hp]
  simp only [attach,ite_eq_right (safe ho hp),hc]
  ring

omit [NeZero K] in
/-- 不假设已知二幂因子。真实装载从原数抽出的因子就是间距对应的二幂。 -/
theorem automatic {s p : ℕ} (hs : 0 < s) (hp : 3 ≤ p)
    (he : n = Spaced.rep (2^(2*s)) p) : n%2 = 1 ∧ stop n := by
  let X := 2^(2*s)
  let y := Spaced.rep X (p-2)
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hn : n = X*(X*y+1)+1 := by
    rw [he,show p = p-2+1+1 by omega,Spaced.rep,Spaced.rep]
  have hd : 2 ∣ X := dvd_pow_self _ (by omega : 2*s ≠ 0)
  have ho : n%2 = 1 := by have := dvd_mul_of_dvd_left hd (X*y+1); omega
  have hu : 1 < n := by have := Nat.le_mul_of_pos_right X (show 0 < X*y+1 by omega); omega
  have hf : factor n = X := by
    have hh := unique (r := 2*s-1) (u := X*y/2) ho hu (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)]
      have := dvd_mul_of_dvd_left hd y
      rw [show 2*(X*y/2) = X*y by omega]
      exact hn)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)] at hh
  refine ⟨ho,?_⟩
  unfold stop
  rw [hf,he]
  exact catches hs hp

theorem rescued (hK : 13764 ≤ K) (hb : 2*K ≤ n.size)
    {s p : ℕ} (hs : 0 < s) (hp : 3 ≤ p) (he : n = Spaced.rep (2^(2*s)) p) (c : Bits) :
    ((plan (attach B)).plan.machine e).ans n c = (false,[]) ∧
    ((plan (attach B)).plan.machine e).v n c < CM.V n.size := by
  obtain ⟨ho,h⟩ := automatic hs hp he
  exact reject B e ho hK hb h c

end
end BitRace.Replay.Composite.GapCheck

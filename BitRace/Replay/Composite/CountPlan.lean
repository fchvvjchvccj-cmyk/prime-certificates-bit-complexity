import BitRace.Replay.Composite.CountPass

/-! 将计数筛接在原偶间距筛之后。仅通过形状检查才进入计数轮。 -/
namespace BitRace.Replay.Composite.CountGap

open Radix Radix.Pre Columns BitRace.Replay.Composite.Dyadic
open Classical
noncomputable section

variable {A V : Type} {K n k : ℕ} {W : Screen.Filter A}

def gap (n : ℕ) := (factor n).size-1
def quot (n : ℕ) := (n-1)/factor n
def stop (n : ℕ) := hit n (gap n) (quot n)
def bill (K n : ℕ) := passes n (gap n) (quot n) * GapCheck.fee K n
def front (K n : ℕ) := setup K n + work K n + GapCheck.fee K n + bill K n

theorem gap_eq (hf : factor n = 2^k) : gap n = k := by
  have h : (2^k : ℕ).size = k+1 :=
    le_antisymm (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)))
      (Nat.lt_size.mpr le_rfl)
  rw [gap,hf,h,Nat.add_sub_cancel]

theorem source (ho : n%2 = 1) (hn : 1 < n) :
    0 < gap n ∧ gap n < n.size ∧ factor n = 2^(gap n) ∧ n = 2^(gap n)*quot n+1 := by
  obtain ⟨hf,hl,_,r,u,hx,he⟩ := Dyadic.spec ho hn
  have ha : factor n = 2^(gap n) := by rw [gap_eq hx,hx]
  refine ⟨by rw [gap_eq hx]; omega,Nat.lt_size.mpr (ha ▸ hl.le),ha,?_⟩
  rw [quot,← ha,show n-1 = factor n*(2*u+1) by omega,Nat.mul_div_cancel_left _ hf]
  exact he

theorem safe (ho : n%2 = 1) (hp : n.Prime) : ¬ stop n :=
  fun h => sound (source ho hp.one_lt).2.2.2 h hp

theorem automatic {p : ℕ} (hk : 2 ≤ k) (hp : k < p)
    (he : n = Spaced.rep (2^k) p) : n%2 = 1 ∧ stop n := by
  obtain ⟨ho,hf,h⟩ := catches hk hp he
  exact ⟨ho,by rw [stop,gap_eq hf,quot,hf]; exact h⟩

theorem charged {p : ℕ} (hk : 2 ≤ k) (hp : k < p)
    (he : n = Spaced.rep (2^k) p) :
    bill K n = (p.size+2) * (36*height K n.size+2) := by
  obtain ⟨_,hf,h⟩ := catches hk hp he
  rw [bill,gap_eq hf,quot,hf,passes,ite_eq_left h.1,he, count (by omega),max_eq_left hp.le]
  rfl

theorem size_bound {b : ℕ} (hb : 27528 ≤ b) : 200*b.size ≤ b := by
  have big (x : ℕ) (hx : 16 ≤ x) : 200*(x+1) ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [pow_succ]; omega
  have hs := Nat.size_le.mpr (show b < 2^(b/200) by have := big (b/200) (by omega); omega)
  omega

theorem limit (hg : gap n < n.size) :
    passes n (gap n) (quot n) ≤ n.size.size + 2 := by
  have hd : ones n ≤ n.size := by
    rw [← Nat.size_eq_bits_len]
    exact List.count_le_length
  have h : (max (ones n) (gap n)).size ≤ n.size.size :=
    Nat.size_le.mpr ((max_le hd hg.le).trans_lt (Nat.lt_size_self _))
  unfold passes
  split <;> omega

theorem short (ho : n%2 = 1) (hK : 13764 ≤ K) (hb : 2*K ≤ n.size) :
    front K n + 3 < CM.V n.size := by
  have hn : 1 < n := Nat.lt_size.mp (show 1 < n.size by omega)
  have hl := limit (source ho hn).2.1
  have h := (bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : 12*(setup K n + GapCheck.fee K n + bill K n + 3) ≤ 7*n.size^2 := by
    have hs : setup K n + GapCheck.fee K n + 3 ≤ 128*n.size := by
      unfold setup GapCheck.fee height
      omega
    have hf : GapCheck.fee K n ≤ 74*n.size := by unfold GapCheck.fee height; omega
    have hc : bill K n ≤ (n.size.size+2)*(74*n.size) := Nat.mul_le_mul hl hf
    have hx := Nat.mul_le_mul_right n.size (size_bound (show 27528 ≤ n.size by omega))
    have hy := Nat.mul_le_mul_right n.size (show 27528 ≤ n.size by omega)
    nlinarith only [hs,hc,hx,hy,Nat.zero_le n.size]
  have := Pre.budget hK hb n (factor n) ht
  unfold front work
  omega

structure Tail (K : ℕ) (W : Screen.Filter A) (V : Type) where
  L : V → Cmd V
  q : V
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → Dyadic.hit n = false →
    ¬ GapCheck.stop n → ¬ stop n →
    Runs L q [] (packet (height K n.size) n (factor n) (quot n)) [] (tree n)

variable [NeZero K] [Fintype V] (B : Tail K W V)

def attach : GapCheck.Tail K W (State V) where
  L := code B.L B.q
  q := entry V
  tree n := pad (bill K n) (if stop n then .halt false else B.tree n)
  runs n ho hw hm hg := by
    have hn : 1 < n := by simp [blocked] at hw; omega
    obtain ⟨hf,hl,_⟩ := Dyadic.spec ho hn
    obtain ⟨hp,hk,he,_⟩ := source ho hn
    have h := (Pre.valid (NeZero.pos K) hf hl).1
    have hu : quot n < 2^height K n.size := (Nat.div_le_self _ _).trans_lt (by omega)
    have hb : gap n < height K n.size := hk.trans_le (Nat.size_le.mpr h)
    change Runs _ _ [] (packet _ n (factor n) (quot n)) [] _
    have hx := B.runs n ho hw hm hg
    rw [he] at hx ⊢
    exact pass h hu hb hp hx

abbrev PC (K : ℕ) (A V : Type) [Fintype V] := Core K A (GapCheck.State (State V))
def machine := plan (GapCheck.attach (attach B))

variable (e : Addr (PC K A V ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem clock (ho : n%2 = 1) (hw : blocked W n = false) (hm : Dyadic.hit n = false)
    (hg : ¬ GapCheck.stop n) (c : Bits) :
    ((machine B).plan.machine e).v n c =
      front K n + 2 + (if stop n then 1 else (B.tree n).time c) := by
  rw [machine,GapCheck.clock (attach B) e ho hw hm,ite_eq_right hg]
  simp only [attach,time,front]
  split
  · rw [Tree.time]; omega
  · omega

theorem reject_all (ho : n%2 = 1) (hK : 13764 ≤ K) (hb : 2*K ≤ n.size)
    (h : stop n) (c : Bits) :
    ((machine B).plan.machine e).ans n c = (false,[]) ∧
    ((machine B).plan.machine e).v n c < CM.V n.size := by
  by_cases early : (blocked W n || Dyadic.hit n) = true
  · exact caught (GapCheck.attach (attach B)) e ho hK hb early c
  by_cases hg : GapCheck.stop n
  · exact GapCheck.reject (attach B) e ho hK hb hg c
  have ⟨hw,hm⟩ : blocked W n = false ∧ Dyadic.hit n = false := by simpa using early
  have ha (i : ℕ) (t : Tree) : (pad i t).accept c = t.accept c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  rw [clock B e ho hw hm hg,ite_eq_left h]
  refine ⟨?_,short ho hK hb⟩
  rw [machine,Dyadic.accept _ e ho,ite_eq_right early]
  simp only [GapCheck.attach,attach,ha,ite_eq_right hg,ite_eq_left h,Tree.accept,Bool.false_and]

theorem rescued {j p : ℕ} (hK : 13764 ≤ K) (hb : 2*K ≤ n.size)
    (hj : 2 ≤ j) (hp : j < p) (he : n = Spaced.rep (2^j) p) (c : Bits) :
    ((machine B).plan.machine e).ans n c = (false,[]) ∧
    ((machine B).plan.machine e).v n c < CM.V n.size := by
  obtain ⟨ho,h⟩ := automatic hj hp he
  exact reject_all B e ho hK hb h c

theorem prime_credit (ho : n%2 = 1) (hp : n.Prime) (R : ℚ) :
    ((machine B).wrapped n).credit R =
      (B.tree n).credit R - (setup K n + work K n + GapCheck.fee K n + bill K n + 1 : ℚ) := by
  have hc (i : ℕ) (t : Tree) : (pad i t).credit R = t.credit R - i := by
    induction i with
    | zero => simp [pad]
    | succ i ih =>
      rw [pad,Function.iterate_succ_apply',Tree.credit]
      unfold pad at ih
      rw [ih]
      push_cast
      ring
  rw [machine,GapCheck.prime_credit (attach B) ho hp]
  simp only [attach,ite_eq_right (safe ho hp),hc]
  ring

end
end BitRace.Replay.Composite.CountGap

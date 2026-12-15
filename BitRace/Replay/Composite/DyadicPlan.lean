import BitRace.Replay.Composite.Dyadic
import BitRace.Replay.Composite.Integration

namespace BitRace.Replay.Composite.Dyadic

open Radix Radix.Pre BitRace.Replay.Composite.Affine Columns
noncomputable section

variable {A V : Type} {K : ℕ} [NeZero K] {W : Screen.Filter A}

def screen (K : ℕ) [NeZero K] (W : Screen.Filter A) : Loader.Rule (Q K × A) (w K) where
  advance := fun q d => ((rule K).advance q.1 d,W.update q.2 d)
  out q := (rule K).out q.1
  suffix q := (rule K).suffix q.1
  reject q := (rule K).reject q.1 || W.test q.2

theorem combine (W : Screen.Filter A) (q : Q K) (a : A) (x : Bits) :
    Loader.data (screen K W) (q,a) x = Loader.data (rule K) q x ∧
    x.foldl (screen K W).advance (q,a) = (x.foldl (rule K).advance q,x.foldl W.update a) := by
  induction x generalizing q a with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    obtain ⟨h₁,h₂⟩ := ih ((rule K).advance q d) (W.update a d)
    exact ⟨congrArg (List.append ((rule K).out q d).val) h₁,h₂⟩

def blocked (W : Screen.Filter A) (n : ℕ) := decide (n = 1) || decide (W.blocks n)

def hit (n : ℕ) := output n (factor n)
def work (K n : ℕ) := Pre.cost K n.size n (factor n)
def setup (K n : ℕ) := n.size + 27*height K n.size + 1

theorem safe {n : ℕ} (hp : n.Prime) (ho : n%2 = 1) (W : Screen.Filter A) :
    blocked W n = false ∧ hit n = false := by
  have hf := (spec ho hp.one_lt).1
  exact ⟨by simp [blocked,hp.ne_one,W.safe hp ho],
    Bool.eq_false_iff.mpr (fun h => Pre.sound hp.pos hf h hp)⟩

/-- 后端只处理全筛漏过的奇数。整数带耗尽，A 留有 n、最大二幂因子和奇商，B 空。 -/
structure Backend (K : ℕ) (W : Screen.Filter A) (V : Type) where
  L : V → Cmd V
  q : V
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → hit n = false →
    Runs L q [] (packet (height K n.size) n (factor n) ((n-1)/factor n)) [] (tree n)

variable [Fintype V] (B : Backend K W V)

abbrev Core (K : ℕ) (A V : Type) [Fintype V] :=
  Loader.PC (Q K × A) (StatePC (base K) V) (w K)

def tailTree (n : ℕ) :=
  if blocked W n then Tree.halt false
  else pad (work K n) (if hit n then .halt false else B.tree n)

def plan : OddPlan (Core K A V) where
  K := Loader.table (screen K W) (Pre.table (base K) B.L B.q)
    (entry (machine (base K)) V (true,.init))
  start := Loader.emit (.inl (state K false 1,W.start)) (first K).val
  tree n := pad (setup K n) (tailTree B n)
  runs n ho := by
    obtain ⟨he,hr⟩ := loaded (K := K) ho
    obtain ⟨hd,hs⟩ := combine W (state K false 1) W.start n.bits.tail
    have heq : (screen K W).reject
        (n.bits.tail.foldl (screen K W).advance (state K false 1,W.start)) = blocked W n := by
      rw [hs]
      simp [screen,hr,blocked,Screen.Filter.blocks]
    have hb : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
    have hh : setup K n = n.bits.tail.length + 3*((first K).val ++
        Loader.data (screen K W) (state K false 1,W.start) n.bits.tail).length + 2 := by
      rw [hd,he,packet_length,List.length_tail,Nat.size_eq_bits_len,setup]
      omega
    rw [hh,tailTree,← heq]
    apply Loader.runs
    intro h
    rw [heq] at h
    have hn : 1 < n := by simp [blocked] at h; omega
    obtain ⟨hf,hl,_⟩ := spec ho hn
    have hK := NeZero.pos K
    obtain ⟨hfit,hv⟩ := valid hK hf hl
    rw [hd,he]
    exact compiled (B := base K) (one_lt_pow₀ (by decide : 1 < 2) hK.ne')
      (bounds (by omega : 0 < 2*K) hb).1 (height_eq K n.size) hfit hl hv (B.runs n ho h)

variable {k n : ℕ} (e : Addr (Core K A V ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem finite [Fintype A] (B : Backend K W V) :
    ∃ m, ∃ e : Addr (Core K A V ⊕ OddPlan.Extra) ≃ Fin (m+1),
      e (active (plan B).plan.start) = 0 := addresses _

theorem clock (ho : n%2 = 1) (c : Bits) :
    ((plan B).plan.machine e).v n c =
      setup K n + 2 + (if blocked W n then 1
        else work K n + (if hit n then 1 else (B.tree n).time c)) := by
  change ((plan B).wrapped n).time c + 1 = _
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.time]
  change (pad (setup K n) (tailTree B n)).time c + 1 + 1 = _
  rw [time,tailTree]
  split
  · rw [Tree.time]; omega
  · rw [time]; split
    · rw [Tree.time]; omega
    · omega

theorem accept (ho : n%2 = 1) (c : Bits) :
    ((plan B).plan.machine e).ans n c =
      (if blocked W n || hit n then false else (B.tree n).accept c,[]) := by
  have ha (i : ℕ) (z : Tree) : (pad i z).accept c = z.accept c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  change (((plan B).wrapped n).accept c,[]) = _
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.accept]
  simp only [plan,ha,tailTree]
  cases blocked W n <;> cases hit n <;> simp [ha,Tree.accept]

theorem prime_credit (ho : n%2 = 1) (hp : n.Prime) (R : ℚ) :
    ((plan B).wrapped n).credit R =
      (B.tree n).credit R - (setup K n + work K n + 1 : ℚ) := by
  have hc (i : ℕ) (t : Tree) : (pad i t).credit R = t.credit R - i := by
    induction i with
    | zero => simp [pad]
    | succ i ih =>
      rw [pad,Function.iterate_succ_apply',Tree.credit]
      unfold pad at ih
      rw [ih]
      push_cast
      ring
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.credit]
  obtain ⟨h₁,h₂⟩ := safe hp ho W
  simp only [plan,tailTree,h₁,h₂,Bool.false_eq_true,↓reduceIte,hc]
  ring

omit [NeZero K] in
theorem short (hK : 13764 ≤ K) (hb : 2*K ≤ n.size) :
    setup K n + work K n + 3 < CM.V n.size := by
  have h := (bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : 12*(setup K n+3) ≤ 7*n.size^2 := by
    have hs : setup K n + 3 ≤ 56*n.size := by unfold setup height; omega
    nlinarith [show 27528 ≤ n.size by omega]
  have := Pre.budget hK hb n (factor n) ht
  unfold work
  omega

theorem caught (ho : n%2 = 1) (hK : 13764 ≤ K) (hb : 2*K ≤ n.size)
    (h : blocked W n || hit n) (c : Bits) :
    ((plan B).plan.machine e).ans n c = (false,[]) ∧
    ((plan B).plan.machine e).v n c < CM.V n.size := by
  rw [accept B e ho,ite_eq_left h,clock B e ho]
  have := short hK hb
  split
  · exact ⟨rfl,by omega⟩
  · have hh : hit n = true := by
      rename_i hm
      simpa [hm] using h
    rw [ite_eq_left hh]
    exact ⟨rfl,by omega⟩

/-- 精确剩余义务只涉及未命中的奇合数和后端完整叶。 -/
theorem exact (hK : 13764 ≤ K) :
    AllNonprimes ((plan B).plan.machine e) ↔
      ∃ b₀ ≥ 2*K, ∀ n : ℕ, n%2 = 1 → b₀ ≤ n.size → ¬ n.Prime →
        blocked W n = false → hit n = false → ∀ z ∈ (B.tree n).leaves,
        setup K n + work K n + (B.tree n).ticks z + z.length + 3 < CM.V n.size := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨max a (2*K),by omega,fun n ho hb hp hw hm z hz => ?_⟩
    have hv := h n.size (by omega) n hp rfl z
    rw [clock B e ho,hw,hm,Tree.time_ticks hz] at hv
    simp only [Bool.false_eq_true,↓reduceIte] at hv
    omega
  · rintro ⟨a,ha,h⟩
    refine ⟨a,?_⟩
    rintro b hb n hp rfl c
    by_cases ho : n%2 = 1
    · by_cases he : (blocked W n || hit n) = true
      · exact (caught B e ho hK (by omega) he c).2
      have ⟨hw,hm⟩ : blocked W n = false ∧ hit n = false := by simpa using he
      obtain ⟨z,hz,hc⟩ := (B.tree n).dominated c
      have := h n ho hb hp hw hm z hz
      rw [Tree.time_ticks hz] at hc
      rw [clock B e ho,hw,hm]
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · have he := ((plan B).even_limit (n := n) (by omega)
        (fun eq => hp (eq.symm ▸ Nat.prime_two)) c).2
      change ((plan B).wrapped n).time c + 1 < _
      have := short hK (ha.trans hb)
      unfold setup at this
      omega

end
end BitRace.Replay.Composite.Dyadic

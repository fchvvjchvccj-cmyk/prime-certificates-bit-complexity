import BitRace.Replay.TowerPanel
import BitRace.Replay.TowerLocal

/-! 两条分支从空栈实读到交接。命中给出二幂模数，未命中也计最后一轮。 -/
namespace BitRace.Tower
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K n s : ℕ} {S : Type} (e : Lane K ≃ Column (width K))
  (go : Bool → Bool → S) (P : S → Cmd S) {tree : Tree}

def value (n s : ℕ) := term (addend (mode n)) (base (mode n)) s

def hit (n s : ℕ) := decide (value n s=target n)

def total (K n s : ℕ) :=
  loadPrice K n.size + bill K (space K n.size) (addend (mode n)) (base (mode n)) s

def output (e : Lane K ≃ Column (width K)) (n s : ℕ) :=
  stack (ready e (space K n.size) (addend (mode n)) (value n s) (target n)) []

def Cross (n s : ℕ) :=
  FirstCross (addend (mode n)) (base (mode n)) (target n) s

theorem finite [Fintype S] : Nonempty (Fintype (Panel K S)) := ⟨inferInstance⟩

theorem start (hn : 5<n) : ∃ s, 0<s ∧ Cross n s := by
  obtain ⟨hx,_,_,lo⟩ := settings (mode n) (le_refl 3)
  exact locate _ hx (by unfold target;omega)

theorem from_empty (hk : 3≤K) (hn : 5<n) (odd : n%2=1)
    (pos : 0<s) (cross : Cross n s)
    (fit : grow (addend (mode n)) (target n) < (2^K)^space K n.size)
    (r : Runs P (go (mode n) (hit n s)) [] (output e n s) (List.replicate s true) tree) :
    Runs (panel e go P) (.inl false) n.bits [] [] (timed (total K n s) tree) := by
  obtain ⟨hx,hi,_⟩ := settings (mode n) hk
  rw [total,timed_add]
  refine load e go P hk hn odd (run e (go (mode n)) P (by omega) hx
    (by omega) pos cross fit ?_)
  rw [List.append_nil]
  exact r

theorem load_bound {b : ℕ} (hb : 131072≤b) : loadPrice 16384 b ≤ 20*b := by
  have up : 16384*(b/16384) ≤ b := Nat.mul_div_le b _
  change b+3+262152*(b/16384+1) ≤ 20*b
  nlinarith only [hb,up]

theorem complete {e : Lane 16384 ≃ Column (width 16384)} (hb : 131072 ≤ n.size)
    (odd : n%2=1) (pos : 0<s) (cross : Cross n s) :
    49*total 16384 n s ≤ n.size^2 ∧
    (Runs P (go (mode n) (hit n s)) [] (output e n s) (List.replicate s true) tree →
      Runs (panel e go P) (.inl false) n.bits [] [] (timed (total 16384 n s) tree)) := by
  have hn : 5<n := by
    by_contra! bad
    have h := Nat.size_le_size bad
    have : Nat.size 5=3 := by decide
    omega
  obtain ⟨hx,_,hc,_⟩ := settings (mode n) (le_refl 3)
  have cap := Nat.size_le_size (show target n≤n by unfold target;omega)
  constructor
  · have price := budget hb hx pos cross cap
    have b : 131072*n.size≤n.size^2 := by rw [sq];exact Nat.mul_le_mul_right _ hb
    change 49*(loadPrice 16384 n.size +
      bill 16384 (rooms n.size) (addend (mode n)) (base (mode n)) s) ≤ _
    have := load_bound hb
    omega
  · exact from_empty e go P (by decide) hn odd pos cross (fits hb cap hc)

theorem identify (hn : 5<n) (h : hit n s=true) :
    (mode n=false ∧ n=term 0 2 s+1) ∨ (mode n=true ∧ n=term 4 3 s+2) := by
  cases v : mode n <;> simp [hit,value,target,v,base,addend,offset] at h ⊢ <;> omega

end BitRace.Tower

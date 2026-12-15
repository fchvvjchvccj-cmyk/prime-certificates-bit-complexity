import RaceInlineNarrow

namespace BitRace.OrbitEnd.Inline.Narrow
open EF.Criterion Replay Sweep MulDigit
open LucasWatch (attach attached)
open Hardware (Full Flags init accept)

abbrev Slot (K : ℕ) := PC (Mont.State K × Flags) (MulDigit.width K)
abbrev Control (K : ℕ) := Slot K ⊕ Bool
def initial (K : ℕ) : Slot K := .enter false (Mont.initial K,Hardware.init)
def wire {K : ℕ} : Slot K → Control K
  | .done (q,s) => if q.mark then .inr (accept s) else .inl (initial K)
  | p => .inl p

variable {K N x y n k : ℕ} (e : Full K)

def program : Control K → Cmd (Control K)
  | .inl p => command (attach (Mont.rule e) (observe e)) wire p
  | .inr v => .halt v

theorem wired : Connected (program e) (attach (Mont.rule e) (observe e)) wire := by
  intro p hp
  cases p with
  | done q => exact (hp q rfl).elim
  | _ => rfl

theorem finite (K : ℕ) :
    ∃ k, ∃ j : Replay.Addr (Control K) ≃ Fin (k+1), j (active (.inl (initial K)))=0 :=
  Replay.addresses (S:=Control K) (.inl (initial K))

variable (j : Replay.Addr (Control K) ≃ Fin (k+1)) (u a b : Bits)
    (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
include hN ho hR hx hy

theorem halt :
    Runs (program e) (.inl (initial K)) u (stack (rows e N x y n 0 1) a) b
      (timed (Mont.bill K N) (.halt (hit n x y))) := by
  obtain ⟨hz,hc⟩ := Mont.redc ho hR hx hy
  suffices aux : ∀ i, i<N → Runs (program e) (wire (initial K)) u (stack (Mont.frame e N x y n i) a) b
      (timed ((N-i)*cost (MulDigit.width K) N) (.halt (hit n x y))) by
    simpa only [show wire (initial K)=.inl (initial K) from rfl,Nat.sub_zero,Mont.bill,Mont.frame,pow_zero,Nat.div_one,Mont.running] using aux 0 hN
  intro i hi
  induction hi' : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rw [show j=1+(N-(i+1)) by omega,add_mul,one_mul,timed_add]
    have hl : (Mont.frame e N x y n i).length=N := by rw [Mont.frame,length_rows]
    rw [←congrArg (cost (MulDigit.width K)) hl]
    apply both_runs (wired e) (q:=(Mont.initial K,Hardware.init))
    obtain ⟨hw,hm⟩ := Mont.round e (by omega : 0<n) hR hx hy hi
    rw [attached,wire,hw]
    by_cases last : i+1=N
    · rw [ite_eq_left (hm.mpr last),last,Nat.sub_self,zero_mul,
        Mont.finish e y n (by omega : x<(2^K)^N),verdict e ho hR hz hc]
      exact .halt rfl
    · rw [ite_eq_right (mt hm.mp last),hl]
      exact ih (N-(i+1)) (by omega) (i:=i+1) (by omega) rfl

theorem verifier (c : Bits) (t : ℕ) :
    loop (compile j (program e) false) false t (j (active (.inl (initial K)))) u c
      (stack (rows e N x y n 0 1) a) b [] =
    if Mont.bill K N+2≤t then some (hit n x y && c.isEmpty,[]) else none := by
  rw [(halt e u a b hN ho hR hx hy).ver j,timed_time,(Hardware.answer _ _ _).1]
  simp only [Tree.time,show 1+Mont.bill K N+1=Mont.bill K N+2 by omega]

theorem generator (o : Bits) (t : ℕ) :
    loop (compile j (program e) true) true t (j (active (.inl (initial K)))) u []
      (stack (rows e N x y n 0 1) a) b o =
    if Mont.bill K N+1≤t then some (hit n x y,o.reverse) else none := by
  rw [(halt e u a b hN ho hR hx hy).gen j (Hardware.answer _ _ []).2,timed_time,(Hardware.answer _ _ _).1]
  simp [Tree.time,Nat.add_comm]

end BitRace.OrbitEnd.Inline.Narrow

import MultiLoop
import MultiRows

/-! 各行输入允许独立单位缩放，末段的总燃料与真假结果无关。 -/
namespace BitRace.OrbitEnd.Multi
open EF.Criterion Replay Sweep Feed LucasSweep Credit

variable {n K N x y k e : ℕ} {xs : List ℕ} {rs : List Row} {L : List Packet}

def Represents (n : ℕ) (r : Row) (v : ℕ) :=
  v<2*n ∧ ∃ c : ZMod n, IsUnit c ∧ (v:ZMod n)=c*dropAt n r

theorem product (ok : List.Forall₂ (Represents n) rs xs) :
    (∀ v ∈ xs, v<2*n) ∧ ∃ c : ZMod n, IsUnit c ∧ (xs.prod:ZMod n)=c*delta n rs := by
  induction ok with
  | nil => exact ⟨by simp,1,isUnit_one,by simp [delta]⟩
  | cons h _ ih =>
    obtain ⟨s,a,u,g⟩ := ih
    obtain ⟨l,b,v,f⟩ := h
    refine ⟨by rw [List.forall_mem_cons]; exact ⟨l,s⟩,b*a,v.mul u,?_⟩
    rw [List.prod_cons,Nat.cast_mul,f,g,mul_mul_mul_comm]
    simp [delta]

def pass (n : ℕ) (rs : List Row) := decide (delta n rs ≠ 0)

theorem canonical (hn : 0<n) (rs : List Row) :
    List.Forall₂ (Represents n) rs (rs.map fun r => (dropAt n r).val) := by
  have : NeZero n := ⟨hn.ne'⟩
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons ⟨(ZMod.val_lt _).trans_le (by omega),1,isUnit_one,by simp⟩ ih

theorem verify (d : Codec K) (u a b : Bits) (hn : 0<N) (ho : Odd n)
    (room : 4*n≤(2^K)^N) (rep : List.Forall₂ (Represents n) rs (x::y::xs)) :
    Runs (machine d) (start K) u (stack (ready d N x n) a)
      (stack (ready d N y n) (tape d N n b xs))
      (timed (passes K N (xs.length+1)) (.halt (pass n rs))) := by
  obtain ⟨sz,c,unit,eq⟩ := product rep
  have h : hit n (x::y::xs) = pass n rs := by
    apply Bool.eq_iff_iff.mpr
    rw [hit,pass,decide_eq_true_eq,decide_eq_true_eq,eq]
    exact not_congr ⟨fun t => unit.mul_left_cancel (by rw [t,mul_zero]),fun t => by rw [t,mul_zero]⟩
  rw [←h]
  simp only [List.forall_mem_cons] at sz
  exact run d u a b hn ho room xs sz.1 sz.2.1 sz.2.2

theorem compiled (d : Codec K) (j : Replay.Addr (Control K) ≃ Fin (k+1))
    (u a b c : Bits) (hn : 0<N) (ho : Odd n) (room : 4*n≤(2^K)^N)
    (rep : List.Forall₂ (Represents n) rs (x::y::xs)) (ok : Ready n e rs L) :
    let t := passes K N (xs.length+1)+2
    let eval := fun m => loop (compile j (machine d) false) false m (j (active (start K))) u c
      (stack (ready d N x n) a) (stack (ready d N y n) (tape d N n b xs)) []
    eval t=some (pass n rs && c.isEmpty,[]) ∧ eval (t-1)=none ∧
    ((pass n rs && c.isEmpty)=true → n.Prime) := by
  have h := ver j (verify d u a b hn ho room rep) c
  refine ⟨(h _).trans (ite_eq_left le_rfl),(h _).trans (ite_eq_right (by omega)),?_⟩
  intro yes
  exact sound ok (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)

end BitRace.OrbitEnd.Multi

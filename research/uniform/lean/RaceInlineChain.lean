import RaceInlineStage

/-! 三段共用一种列布局。完成态直接接到下一段入口，不在栈外保存整帧。 -/
namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep MulDigit
open LucasWatch (attach)

inductive Leg where
  | first | middle | last
  deriving DecidableEq

instance : Fintype Leg := Fintype.ofList [.first,.middle,.last] (by intro j;cases j <;> decide)

abbrev Addr (K : ℕ) (S : Type) := (Leg × Place K) ⊕ S

variable {K N x y n f g : ℕ} {S : Type} (e : Full K) (d : Codec K)
  (exit : Bool → S) (next : S → Cmd (Addr K S))

def dest : Leg → Bool → Addr K S
  | .first,_ => .inl (.middle,start K)
  | .middle,_ => .inl (.last,start K)
  | .last,v => .inr (exit v)

def wire (j : Leg) : Place K → Addr K S
  | .done (q,s) => if q.mark then dest exit j (accept s) else .inl (j,start K)
  | p => .inl (j,p)

def code : Addr K S → Cmd (Addr K S)
  | .inl (j,p) => command (attach (rule e d) (observe e d)) (wire exit j) p
  | .inr r => next r

theorem wired (j : Leg) : Wired (code e d exit next) e d (wire exit j) (dest exit j) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro p hp
  cases p with
  | done q => exact (hp q rfl).elim
  | _ => rfl

def hit (n x y f g : ℕ) := decide ((x:ZMod n)*y*f*g≠0)

theorem hitEq {z t v : ℕ} (ho : Odd n)
    (a : (2^K)^N*z ≡ x*y [MOD n]) (b : (2^K)^N*t ≡ z*f [MOD n])
    (c : (2^K)^N*v ≡ t*g [MOD n]) :
    decide ((v:ZMod n)≠0)=hit n x y f g := by
  let R := (2^K)^N
  have hu := (ZMod.isUnit_iff_coprime R n).mpr (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
  have h₁ : (R:ZMod n)*z=(x:ZMod n)*y := by
    rw [←Nat.cast_mul,←Nat.cast_mul];exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr a
  have h₂ : (R:ZMod n)*t=(z:ZMod n)*f := by
    rw [←Nat.cast_mul,←Nat.cast_mul];exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr b
  have h₃ : (R:ZMod n)*v=(t:ZMod n)*g := by
    rw [←Nat.cast_mul,←Nat.cast_mul];exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr c
  have he : (x:ZMod n)*y*f*g=(R:ZMod n)^3*v := by
    rw [←h₁,mul_assoc (R:ZMod n) (z:ZMod n),←h₂,←mul_assoc (R:ZMod n),mul_assoc _ (t:ZMod n),←h₃]
    ring
  have iff : (R:ZMod n)^3*v=0 ↔ (v:ZMod n)=0 :=
    ⟨fun h => (hu.pow 3).mul_left_cancel (h.trans (mul_zero _).symm),
     fun h => by rw [h,mul_zero]⟩
  simp only [hit,he,Ne,iff]

variable {u a b : Bits} {tree : Tree}

theorem chain (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N)
    (hx : x<2*n) (hy : y<2*n) (hf : f<2*n) (hg : g<2*n)
    (r : ∀ v : ℕ, v<2*n →
      Runs (code e d exit next) (.inr (exit (hit n x y f g))) u
        (stack (entry e d N v g n g g) a) b tree) :
    Runs (code e d exit next) (.inl (.first,start K)) u (stack (entry e d N x y n f g) a) b
      (timed (3*bill K N) tree) := by
  rw [show 3*bill K N=bill K N+(bill K N+bill K N) by omega,timed_add,timed_add]
  apply stage (wired e d exit next .first) hN ho hR hx hy
  intro z hz hc
  apply stage (wired e d exit next .middle) hN ho hR hz hf
  intro t ht hd
  apply stage (wired e d exit next .last) hN ho hR ht hg
  intro v hv he
  rw [hitEq ho hc hd he]
  exact r v hv

end BitRace.OrbitEnd.Inline.Hardware

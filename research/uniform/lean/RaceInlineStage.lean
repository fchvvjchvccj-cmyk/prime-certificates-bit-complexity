import RaceInlineObserve

/-! 一次乘法从已驻留的四个参数运行到下一帧，保留两栈底和外部输入。
    末帧判零不需要单独扫描。 -/
namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep MulDigit
open LucasWatch (attach attached)

abbrev Place (K : ℕ) := PC (Mont.State K × Flags) (bits K)
def start (K : ℕ) : Place K := .enter false (Mont.initial K,init)
def bill (K N : ℕ) := N*cost (bits K) N

theorem price (K N : ℕ) : bill K N=(24*K+12)*N^2+4*N := by
  unfold bill cost bits;ring

variable {K N x y n f g : ℕ} {S : Type} {P : S → Cmd S} {e : Full K} {d : Codec K}
  {ι : Place K → S} {exit : Bool → S} {u a b : Bits} {tree : Tree}

structure Wired (P : S → Cmd S) (e : Full K) (d : Codec K) (ι : Place K → S) (exit : Bool → S) :
    Prop where
  inside : Connected P (attach (rule e d) (observe e d)) ι
  next : ∀ q s, ι (.done (q,s))=if q.mark then exit (accept s) else ι (start K)

theorem stage (h : Wired P e d ι exit) (hN : 0<N) (ho : Odd n)
    (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
    (r : ∀ z : ℕ, z<2*n → (2^K)^N*z ≡ x*y [MOD n] →
      Runs P (exit (decide ((z:ZMod n)≠0))) u (stack (entry e d N z f n g g) a) b tree) :
    Runs P (ι (start K)) u (stack (entry e d N x y n f g) a) b (timed (bill K N) tree) := by
  obtain ⟨hz,hc⟩ := Mont.redc ho hR hx hy
  suffices aux : ∀ i, i<N → Runs P (ι (start K)) u (stack (frame e d N x y n f g i) a) b
      (timed ((N-i)*cost (bits K) N) tree) by
    simpa only [Nat.sub_zero,bill,entry] using aux 0 hN
  intro i hi
  induction hi' : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rw [show j=1+(N-(i+1)) by omega,add_mul,one_mul,timed_add]
    have hl := size e d N x y n f g i
    have he := congrArg (cost (bits K)) hl
    rw [←he]
    apply both_runs h.inside (q:=(Mont.initial K,init))
    obtain ⟨hm,hw⟩ := round e d (by omega : 0<n) hR hx hy f g hi
    rw [attached,h.next,hw]
    by_cases last : i+1=N
    · rw [ite_eq_left last,ite_eq_left (hm.mpr last),last,Nat.sub_self,zero_mul,
        verdict e d (by omega : 0<n) hR hz]
      exact r _ hz hc
    · rw [ite_eq_right last,ite_eq_right (mt hm.mp last),hl]
      exact ih (N-(i+1)) (by omega) (i:=i+1) (by omega) rfl

end BitRace.OrbitEnd.Inline.Hardware

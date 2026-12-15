import RaceFeedScaled

/-! 用自定义后继取代停机。读完 B 的结束标记时直接跳转，
    交付结果帧和判定位，不要求后继一定接受或拒绝。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

abbrev Port (K : ℕ) (S : Type) := State K ⊕ S

variable {S : Type} {K N n x y X Y : ℕ} (d : Codec K)
  (exit : Bool → S) (next : S → Cmd (Port K S))

def port : Port K S → Cmd (Port K S)
  | .inl (.inl (b,a,j,none)) => .getB (fun _ =>
      Single.pick (Sum.inl ∘ readAt K b a j) (Sum.inl ∘ head d b a j) [])
  | .inl (.inl (b,a,j,some l)) =>
      Single.read true (Sum.inl ∘ readAt K b a j) (Sum.inl ∘ head d b a j) l
  | .inl (.inr (.inl (b,p))) => command (attach (layer d) (watch d)) (Sum.inl ∘ scan b) p
  | .inl (.inr (.inr (.inl v))) => .getB (fun _ => .inr (exit v))
  | .inl (.inr (.inr (.inr v))) => .halt v
  | .inr s => next s

theorem link : Link (port d exit next) d Sum.inl (Sum.inr ∘ exit) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro v p hp
    cases p with
    | done s => exact (hp s rfl).elim
    | _ => rfl
  · intro u a b t s r j c h
    rw [timed_succ]
    apply Runs.getB (j:=fun _ => Single.pick (Sum.inl ∘ readAt K s r j)
      (Sum.inl ∘ head d s r j) []) rfl
    have he : ∀ l, port d exit next ((Sum.inl ∘ readAt K s r j) l)=
        Single.read true (Sum.inl ∘ readAt K s r j) (Sum.inl ∘ head d s r j) l :=
      fun _ => rfl
    exact Single.take (a:=b) (b:=a) (u:=u) (tree:=t) he c h

variable {u a b : Bits} {tree : Replay.Tree} {s : Mode}

theorem onward (rel : Rel x y n X Y s) (hN : 0<N) (ho : Odd n)
    (hR : 4*n≤(2^K)^N) (hx : X<2*n) (hy : Y<2*n)
    (r : ∀ z : ℕ, z<2*n → (2^K)^N*z ≡ X*Y [MOD n] →
      Runs (port d exit next) (.inr (exit (Narrow.hit n X Y))) u (stack (ready d N z n) a) b tree) :
    Runs (port d exit next) (.inl (initial K s)) u (stack (ready d N x n) a)
      (stack (ready d N y n) b) (timed (time K N) tree) := by
  obtain ⟨e⟩ := MulDigit.codec_exists K
  have h : Fits x n X (s.map Prod.fst) ∧ Fits y n Y (s.map Prod.snd) := by
    cases s with
    | none => exact rel
    | some p => cases p;exact rel
  apply relay e d u a b (link d exit next) ho hR hy hx N 0 (zero_add N) hN y n
    (s.map Prod.snd) (s.map Prod.fst) (ready d N x n)
    (by rw [pow_zero,Nat.div_one];exact h.2) (Zip.len d _ _ _)
    (by rw [fixed d h.1,input,ite_eq_left rfl])
  have eq : Narrow.hit n Y X=Narrow.hit n X Y := by unfold Narrow.hit;rw [mul_comm]
  rw [eq]
  obtain ⟨hz,hc⟩ := Mont.redc ho hR hy hx
  exact r _ hz (by rw [mul_comm X Y];exact hc)

theorem route {w : Joint.Cert} (hN : 0<N) (hR : 4*n≤(2^K)^N)
    (p : readySix w n=true) (v : Inputs w n x y s)
    (r : ∀ z : ℕ, z<2*n → Runs (port d exit next) (.inr (exit (w.run n))) u
      (stack (ready d N z n) a) b tree) :
    Runs (port d exit next) (.inl (initial K s)) u (stack (ready d N x n) a)
      (stack (ready d N y n) b) (timed (time K N) tree) := by
  obtain ⟨X,Y,h,o,hx,hy,eq⟩ := valid p v
  apply onward d exit next h hN o hR hx hy
  intro z hz _
  rw [eq]
  exact r z hz

end Stream
end BitRace.OrbitEnd.Feed

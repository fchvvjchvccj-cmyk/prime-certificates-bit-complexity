import BitRace.Replay.StretchCallGcd

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Probe
open Wheel Replay
variable {S I : Type} {K W J n x m : ℕ}
    {A : Adapter I K (5*K+1) m} {e : Wire K} {C : S → Cmd S}
    {go : Bool × Bool → S} {w a b : Bits} {tree : Tree}

variable {f : PC K W → S}

def cost (K J : ℕ) (key : Bits) := Seek.cost K J key+(8*J+2)*Mont.cycle K J

theorem engine [NeZero n] (h : Linked C A e f go) (hk : 8≤K)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (short : 2*key.length+1≤W)
    (out : Runs C (go (hit K J ((Seek.seed K J n true : ℕ) : ZMod n) key)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs C (f (emit K W (word key.reverse).reverse)) w
      (stack (Trim.frame A.raw J n x) a) b (timed (cost K J key) tree) := by
  have down := load h hk odd pos room size stored (Seek.proper pos K J) key out
  let raw := Trim.frame A.raw J n x
  let v := Slide.flow (Seek.enter A e) (Seek.fresh K) raw
  let dst := Dual.pack e J (Seek.seed K J n true) 1 n 1
  obtain ⟨same,save⟩ := Seek.run e (by omega) src (Seek.fresh K)
  have resume : v.1.saved=low K x := by simpa [v,raw,Seek.fresh,size] using save
  have length : raw.length=J := Trim.frame_length A.raw J n x
  have link : Slide.Linked C (Seek.enter A e) (f ∘ PC.read)
      (fun q => f (.seed q.saved (Dual.main K))) := fun q => h (.read q)
  have step := Slide.stage (q:=Seek.fresh K) (next:=v.1) (x:=w) (a:=a) (b:=Drive.put key.reverse b)
    (tree:=timed (J*(2*Mont.cycle K J))
      (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
        (timed (Tail.price K J) tree))) link raw dst (Prod.ext rfl same)
    ((show dst.length=J from len e _ _ _ _ _ _ _).trans length.symm)
    (by rw [resume];exact down)
  have take := write (w:=w) (a:=stack raw a) (b:=b) (tree:=timed (Mont.cycle K raw.length)
      (timed (J*(2*Mont.cycle K J))
        (timed (2*key.length+1+(key.map (Pulse.fee K J)).sum)
          (timed (Tail.price K J) tree)))) h (word key.reverse).reverse
    (by rw [List.length_reverse,word_size,List.length_reverse];exact short)
    (by rw [List.reverse_reverse];exact step)
  rw [List.length_reverse,word_size,List.length_reverse,length,← timed_add,← timed_add,
    ← timed_add,← timed_add] at take
  rw [show cost K J key=2*key.length+1+Mont.cycle K J+
    J*(2*Mont.cycle K J)+(2*key.length+1+(key.map (Pulse.fee K J)).sum)+Tail.price K J
    by unfold cost Seek.cost Tail.price;ring]
  exact take

def program (A : Adapter I K (5*K+1) m) (e : Wire K) (W : ℕ) (exit : Bool × Bool → S) (L : S → Cmd S) :
    PC K W ⊕ S → Cmd (PC K W ⊕ S)
  | .inl q => code A e Sum.inl (Sum.inr ∘ exit) q
  | .inr s => embed Sum.inr (L s)

theorem finite (K W : ℕ) [Fintype S] : Nonempty (Fintype (PC K W ⊕ S)) :=
  ⟨inferInstance⟩

theorem raw [NeZero n] (e : Wire K) (hk : 8≤K) (odd : Odd n) (pos : 1<n)
    (room : 3*n ≤ (2^K)^J) (size : 0<J) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x)) (key : Bits)
    (short : 2*key.length+1≤W)
    (out : Runs C (go (hit K J ((Seek.seed K J n true : ℕ) : ZMod n) key)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e W go C) (.inl (emit K W (word key.reverse).reverse)) w
      (stack (Trim.frame A.raw J n x) a) b (timed (cost K J key) tree) :=
  engine (f:=Sum.inl) (go:=Sum.inr ∘ go) (fun _ => rfl) hk odd pos room size stored src key short
    (relocate (L:=program A e W go C) Sum.inr (fun _ => rfl) out)

end BitRace.PowerClass.Stretch.Sparse.Descend.Probe

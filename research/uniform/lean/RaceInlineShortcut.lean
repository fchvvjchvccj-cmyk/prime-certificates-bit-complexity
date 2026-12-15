import RaceInlineEnd

/-! 把六次分圆入口与原四轨末乘接在一起。正侧恰有两个不同素因子时，
    不需要把负侧的两个降阶差值送入乘法机。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace Credit EF.Criterion Sweep

def readySix (w : Cert) (n : ℕ) :=
  w.layout n && decide (6 ∣ w.F ∧ w.U.dedup=[2,3] ∧ n.size≤total w.book ∧
    sixth (base w n)=0 ∧ (pair (w.a:ZMod n) w.H).1=2)

def rightDigits (w : Cert) (n : ℕ) := (w.L.dedup.map (delta n w.H w.a)).map ZMod.val

variable {w : Cert} {n x y : ℕ}

theorem rightPair (p : readySix w n=true) (v : rightDigits w n=[x,y]) :
    Odd n ∧ x<2*n ∧ y<2*n ∧ Narrow.hit n x y=w.run n := by
  rw [readySix,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨l,h,ls,s,b,eq⟩ := p
  have lay := l
  rw [Cert.layout,decide_eq_true_eq] at lay
  have two := lay.1
  let : NeZero n := ⟨by omega⟩
  have le : ∀ t ∈ rightDigits w n, t<2*n := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    have := ZMod.val_lt z
    omega
  rw [v] at le
  refine ⟨Nat.odd_iff.mpr lay.2.1,le x (by simp),le y (by simp),?_⟩
  have m : (rightDigits w n).map (fun i : ℕ => (i:ZMod n))=w.L.dedup.map (delta n w.H w.a) := by
    rw [rightDigits,List.map_map]
    have hv : (fun i : ℕ => (i:ZMod n)) ∘ ZMod.val=id := by
      funext z;exact ZMod.natCast_zmod_val z
    rw [hv,List.map_id]
  have prod : positive w n=(x:ZMod n)*y := by rw [positive,←m,v];simp
  rw [←runEq,←fastEq w n h ls,fast]
  simp [Narrow.hit,prod,l,s,b,eq]

theorem narrowCompiled {K N k : ℕ} (e : Hardware.Full K)
    (j : Replay.Addr (Narrow.Control K) ≃ Fin (k+1)) (u c a b : Bits)
    (hN : 0<N) (hR : 4*n≤(2^K)^N) (p : readySix w n=true) (v : rightDigits w n=[x,y]) (t : ℕ) :
    loop (Replay.compile j (Narrow.program e) false) false t
      (j (Replay.active (.inl (Narrow.initial K)))) u c
      (stack (MulDigit.rows e N x y n 0 1) a) b [] =
    if Mont.bill K N+2≤t then some ((w.run n && c.isEmpty),[]) else none := by
  obtain ⟨ho,hx,hy,he⟩ := rightPair p v
  rw [Narrow.verifier e j u a b hN ho hR hx hy,he]

theorem emitCompiled {K N k : ℕ} (e : Hardware.Full K)
    (j : Replay.Addr (Narrow.Control K) ≃ Fin (k+1)) (u o a b : Bits)
    (hN : 0<N) (hR : 4*n≤(2^K)^N) (p : readySix w n=true) (v : rightDigits w n=[x,y]) (t : ℕ) :
    loop (Replay.compile j (Narrow.program e) true) true t
      (j (Replay.active (.inl (Narrow.initial K)))) u []
      (stack (MulDigit.rows e N x y n 0 1) a) b o =
    if Mont.bill K N+1≤t then some (w.run n,o.reverse) else none := by
  obtain ⟨ho,hx,hy,he⟩ := rightPair p v
  rw [Narrow.generator e j u a b hN ho hR hx hy,he]

end BitRace.OrbitEnd.Inline

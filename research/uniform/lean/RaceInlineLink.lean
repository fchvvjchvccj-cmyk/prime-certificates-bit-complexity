import RaceInlineFuel
import RaceInlineVerify

/-! 仅在上游已核验的布局、门槛和两个顶层等式下，四因子判零直接决定整份证书。 -/
namespace BitRace.OrbitEnd.Inline
open EF.Criterion Sweep Joint PlusTrace Credit

def Premise (w : Cert) (n : ℕ) :=
  w.layout n=true ∧ n.size≤total w.book ∧ (w.x:ZMod n)^w.F=1 ∧ (pair (w.a:ZMod n) w.H).1=2

def values (w : Cert) (n : ℕ) :=
  w.U.dedup.map (minus n w.F w.x) ++ w.L.dedup.map (delta n w.H w.a)

def digits (w : Cert) (n : ℕ) := (values w n).map ZMod.val

variable {n x y f g : ℕ} {w : Cert}

theorem finalCheck (p : Premise w n) :
    run w n=decide (mask n w.F w.x w.H w.a w.U w.L≠0) := by
  obtain ⟨l,s,t,h⟩ := p
  simp [run,check,prepared,result l,l,t,h,s]

theorem four (p : Premise w n) (v : digits w n=[x,y,f,g]) :
    x<2*n ∧ y<2*n ∧ f<2*n ∧ g<2*n ∧ Hardware.hit n x y f g=run w n := by
  have two : 2≤n := by
    have l := p.1
    rw [Cert.layout,decide_eq_true_eq] at l
    exact l.1
  let : NeZero n := ⟨by omega⟩
  have b : ∀ a ∈ digits w n, a<2*n := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    have := ZMod.val_lt t
    omega
  rw [v] at b
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at b
  refine ⟨b.1,b.2.1,b.2.2.1,b.2.2.2,?_⟩
  have he : (values w n).prod=(x:ZMod n)*(y*(f*g)) := by
    have m : (digits w n).map (fun i : ℕ => (i:ZMod n))=values w n := by
      rw [digits,List.map_map]
      have h : (fun i : ℕ => (i:ZMod n)) ∘ ZMod.val = id := by
        funext z;exact ZMod.natCast_zmod_val z
      rw [h,List.map_id]
    rw [←m,v]
    simp
  rw [values,List.prod_append] at he
  rw [finalCheck p,mask,he,Hardware.hit,mul_assoc,mul_assoc]

theorem compiled {K N k : ℕ} (e : Hardware.Full K) (d : Hardware.Codec K)
    (j : Replay.Addr (Hardware.PC4 K) ≃ Fin (k+1)) (u c a b : Bits)
    (hN : 0<N) (hR : 4*n≤(2^K)^N) (p : Premise w n) (v : digits w n=[x,y,f,g]) (t : ℕ) :
    loop (Replay.compile j (Hardware.table e d) false) false t (j (Replay.active (Hardware.first K)))
      u c (stack (Hardware.entry e d N x y n f g) a) b [] =
    if 3*Hardware.bill K N+2≤t then some ((w.run n && c.isEmpty),[]) else none := by
  obtain ⟨hx,hy,hf,hg,eq⟩ := four p v
  have l := p.1
  rw [Cert.layout,decide_eq_true_eq] at l
  have ho := Nat.odd_iff.mpr l.2.1
  rw [Hardware.verifier e d j u a b hN ho hR hx hy hf hg,eq,runEq]

end BitRace.OrbitEnd.Inline

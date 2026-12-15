import RaceTurnMeter

/-! 允许两次访问之间栈高变化。把较短的变化前缀补零，对齐未变化的后缀。 -/
namespace BitRace.PlusTrace.Turn
open Step Finset

def word (r : ℕ) (s : Bits) := Duo.read (s.take (s.length-r))

theorem pad (r h : ℕ) (s : Bits) (hs : r ≤ s.length) :
    word r (List.replicate h false ++ s)=2^h*word r s := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ,List.cons_append,pow_succ',mul_assoc,←ih]
    let t := List.replicate h false ++ s
    have ht : r ≤ t.length := by simp [t];omega
    change word r (false::t)=2*word r t
    rw [word,List.length_cons,show t.length+1-r=t.length-r+1 by omega]
    simp [Duo.read,word]

def gap (u v : Bits) := (u.length-v.length)+(v.length-u.length)

theorem align {p n r m : ℕ} {u v : Bits} (h : Link u v n)
    (hu : r ≤ u.length) (hv : r ≤ v.length) (hs : n+gap u v ≤ 2*m) :
    ∃ i ≤ m, ∃ j ≤ m,
      (2:ZMod p)^j*word r v-2^i*word r u ∈ small p m := by
  obtain ⟨a,b,w,rfl,rfl,hab⟩ := h
  let i := b.length-a.length
  let j := a.length-b.length
  unfold gap at hs
  simp only [List.length_append] at hs
  have hl : (List.replicate i false ++ a).length = (List.replicate j false ++ b).length := by
    simp [i,j];omega
  have hh : (List.replicate i false ++ a).length ≤ m := by simp [i];omega
  refine ⟨i,by unfold i;omega,j,by unfold j;omega,?_⟩
  have he := Step.difference (p:=p) _ _ w hl ((List.replicate i false ++ a ++ w).length-r) m hh
  have eq : (List.replicate i false ++ a ++ w).length =
      (List.replicate j false ++ b ++ w).length := by simp [i,j];omega
  have hx : (word r (List.replicate j false ++ b ++ w):ZMod p) -
      word r (List.replicate i false ++ a ++ w) ∈ small p m := by
    unfold word
    rw [←eq]
    exact he
  rw [List.append_assoc,List.append_assoc,pad _ _ _ hv,pad _ _ _ hu] at hx
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hx

variable {p : ℕ} {a : Profile p} {c : Choice p} {z : Bits} {t : Replay.Tree}

theorem distance {i j : ℕ} (hij : i<j) (hj : j≤ a.stop)
    (hg : z ∈ t.good) (hr : z ∉ exceptions a c t)
    {u v : Bits} {r n : ℕ} (h : Link u v n) (hu : r ≤ u.length) (hv : r ≤ v.length)
    {x y : ZMod p} (hx : x ∈ c.weights i) (hy : y ∈ c.weights j)
    (hi : (word r u:ZMod p)=x*base p z^a.exp i) (hj' : (word r v:ZMod p)=y*base p z^a.exp j) :
    2*a.score i j ≤ n+gap u v+2*reserve p.size := by
  by_contra! ht
  have hm := a.cap _ _ hij hj
  have hl := a.length
  obtain ⟨k,hk,l,hl',he⟩ := align (p:=p) (m:=a.score i j-reserve p.size) h hu hv (by omega)
  rw [hi,hj',←mul_assoc,←mul_assoc] at he
  apply hr
  apply mem_biUnion.mpr
  refine ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  rw [danger,ite_eq_left (show i<j ∧ j≤ a.stop ∧ reserve p.size ≤ a.score i j from
    ⟨hij,hj,by omega⟩)]
  refine mem_biUnion.mpr ⟨((2:ZMod p)^k*x,2^l*y),mem_product.mpr ⟨?_,?_⟩,
    mem_filter.mpr ⟨hg,he⟩⟩
  · exact mem_image.mpr ⟨(x,k),mem_product.mpr ⟨hx,mem_range.mpr (by omega)⟩,rfl⟩
  · exact mem_image.mpr ⟨(y,l),mem_product.mpr ⟨hy,mem_range.mpr (by omega)⟩,rfl⟩

end BitRace.PlusTrace.Turn

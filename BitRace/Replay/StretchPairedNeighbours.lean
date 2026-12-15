import BitRace.Replay.StretchPairedCoupled
import Mathlib.Data.Nat.Sqrt

/-!
One word, two neighbouring bases. Exclude x=0 and x=-1 explicitly.
For a divisor q of p-1, group the remaining x by their two powers at
height h=(p-1)/q. A collision gives two h-th roots other than one.
The ratios recover the ordered collision even when p is small. This is
a field argument on the prime side only. The verifier never divides.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Neighbours

open Finset

theorem variance {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → ℕ)
    {j : ι} {Q P A T : ℕ} (hj : j ∈ s) (many : s.card≤Q)
    (mass : ∑ i ∈ s, N i=P) (second : ∑ i ∈ s, (N i)^2≤P+A)
    (cap : Q*A≤P^2) (small : P≤T^2) : Q*N j≤P+Q*T := by
  by_contra! no
  have sharp : (2*Q*P)*N j + (Q*T)^2 < Q^2*(N j)^2+P^2 := by
    obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le (show P≤Q*N j by omega)
    have high : Q*T<u := by omega
    rw [show 2*Q*P*N j=2*P*(Q*N j) by ring,← mul_pow,eq]
    linarith only [Nat.pow_lt_pow_left high (by decide : 2≠0)]
  have alle : ∑ i ∈ s, ((2*Q*P)*N i + if i=j then (Q*T)^2 else 0) <
      ∑ i ∈ s, (Q^2*(N i)^2+P^2) := by
    apply sum_lt_sum
    · intro i _
      by_cases e : i=j
      · subst i
        rw [ite_eq_left rfl]
        exact sharp.le
      rw [ite_eq_right e,add_zero]
      linarith only [two_mul_le_add_sq (Q*N i) P]
    exact ⟨j,hj,by rw [ite_eq_left rfl];exact sharp⟩
  have pick : (∑ i ∈ s, if i=j then (Q*T)^2 else (0:ℕ)) = (Q*T)^2 := by simp [hj]
  rw [sum_add_distrib,sum_add_distrib,pick,← mul_sum,mass,
    ← mul_sum,sum_const,smul_eq_mul] at alle
  linarith only [alle,Nat.mul_le_mul_left (Q^2) second,Nat.mul_le_mul_left Q cap,
    Nat.mul_le_mul_right (P^2) many,Nat.mul_le_mul_left (Q^2) small]

variable {p h q : ℕ} [Fact p.Prime]

def domain (p : ℕ) [Fact p.Prime] := (univ.erase (0 : ZMod p)).erase (-1)

theorem live {x : ZMod p} : x∈domain p ↔ x≠0 ∧ x+1≠0 := by
  rw [domain,mem_erase,mem_erase]
  refine ⟨fun hx => ⟨hx.2.1,fun e => hx.1 (by linear_combination e)⟩,?_⟩
  rintro ⟨a,b⟩
  exact ⟨fun e => b (by rw [e,neg_add_cancel]),a,mem_univ _⟩

theorem count (p : ℕ) [Fact p.Prime] : (domain p).card=p-2 := by
  rw [domain,card_erase_of_mem (mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,ZMod.card,show p-1-1=p-2 by omega]

abbrev Pair (p : ℕ) := ZMod p × ZMod p

noncomputable def roots (p : ℕ) [Fact p.Prime] (k : ℕ) :=
  Polynomial.nthRootsFinset k (1 : ZMod p)

noncomputable def bins (p : ℕ) [Fact p.Prime] (q : ℕ) := roots p q ×ˢ roots p q

def key (h : ℕ) (x : ZMod p) : Pair p := (x^h,(x+1)^h)
def fibre (h : ℕ) (v : Pair p) := (domain p).filter (fun x => key h x=v)

def ratios (z : Pair p) : Pair p := (z.1/z.2,(z.1+1)/(z.2+1))

theorem decode {x y a b u v : ZMod p} (ne : x≠y)
    (l : u*y=x) (r : v*(y+1)=x+1) (t : u*b=a) (s : v*(b+1)=a+1) :
    x=a ∧ y=b := by
  have diff : u-v≠0 := by
    intro eq
    have unit : u=1 := by linear_combination r-l+(y+1)*eq
    exact ne (by rw [← l,unit,one_mul])
  have eq : y=b := by
    apply mul_left_cancel₀ diff
    linear_combination l-r-t+s
  exact ⟨by rw [← l,← t,eq],eq⟩

theorem unique {x y a b : ZMod p} (ne : x≠y) (fy : y∈domain p) (fb : b∈domain p)
    (hit : ratios (x,y)=ratios (a,b)) : (x,y)=(a,b) := by
  obtain ⟨n,m⟩ := live.mp fy
  obtain ⟨w,z⟩ := live.mp fb
  have h : x/y=a/b := congrArg Prod.fst hit
  have i : (x+1)/(y+1)=(a+1)/(b+1) := congrArg Prod.snd hit
  obtain ⟨e,f⟩ := decode ne (div_mul_cancel₀ x n) (div_mul_cancel₀ (x+1) m)
    (a:=a) (b:=b) (by rw [h,div_mul_cancel₀ _ w]) (by rw [i,div_mul_cancel₀ _ z])
  exact Prod.ext e f

theorem tag (ph : 0<h) {x y : ZMod p} (ny : y≠0) (ne : x≠y) (same : x^h=y^h) :
    x/y ∈ (roots p h).erase 1 := by
  rw [mem_erase,roots,Polynomial.mem_nthRootsFinset ph,div_pow,same,div_self (pow_ne_zero h ny)]
  exact ⟨fun t => ne ((div_eq_one_iff_eq ny).mp t),rfl⟩

theorem crowd (ph : 0<h) (B : Finset (Pair p)) :
    ∑ v ∈ B, ((fibre h v).offDiag).card ≤ (h-1)^2 := by
  let E := fun v : Pair p => (fibre h v).offDiag
  have dis : (B : Set (Pair p)).PairwiseDisjoint E := by
    intro a _ b _ ne
    refine disjoint_left.mpr ?_
    intro z va vb
    have u := (mem_filter.mp (mem_offDiag.mp va).1).2
    have v := (mem_filter.mp (mem_offDiag.mp vb).1).2
    exact ne (u.symm.trans v)
  let A := (roots p h).erase 1
  have fact {z : Pair p} (hz : z∈B.biUnion E) :
      z.1∈domain p ∧ z.2∈domain p ∧ z.1≠z.2 ∧ key h z.1=key h z.2 := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hz
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hv
    obtain ⟨u,w⟩ := mem_filter.mp a
    obtain ⟨j,k⟩ := mem_filter.mp b
    exact ⟨u,j,c,w.trans k.symm⟩
  have map : (B.biUnion E : Set (Pair p)).MapsTo ratios (A ×ˢ A : Finset (Pair p)) := by
    rintro ⟨x,y⟩ z
    obtain ⟨_,l,n,k⟩ := fact z
    obtain ⟨u,v⟩ := live.mp l
    change (x/y,(x+1)/(y+1)) ∈ A ×ˢ A
    exact mem_product.mpr ⟨tag ph u n (congrArg Prod.fst k),
      tag ph v (fun t => n (add_right_cancel t)) (congrArg Prod.snd k)⟩
  have inj : Set.InjOn ratios (B.biUnion E : Set (Pair p)) := by
    rintro ⟨x,y⟩ t ⟨a,b⟩ s hit
    exact unique (fact t).2.2.1 (fact t).2.1 (fact s).2.1 hit
  have bound := card_le_card_of_injOn ratios map inj
  have le : A.card≤h-1 := by
    have one : (1 : ZMod p) ∈ roots p h :=
      (Polynomial.mem_nthRootsFinset ph _).mpr (one_pow h)
    rw [show A=(roots p h).erase 1 from rfl,card_erase_of_mem one]
    exact Nat.sub_le_sub_right (Coupled.rootBound _ _) 1
  rw [card_product,card_biUnion dis] at bound
  exact bound.trans (by rw [sq];exact Nat.mul_le_mul le le)

theorem moments (ph : 0<h) (pq : 0<q) (e : h*q=p-1) :
    (∑ v ∈ bins p q, (fibre h v).card)=p-2 ∧
    (∑ v ∈ bins p q, (fibre h v).card^2)≤p-2+(h-1)^2 := by
  have loc : (domain p : Set (ZMod p)).MapsTo (key h) (bins p q) := by
    intro x hx
    obtain ⟨u,v⟩ := live.mp hx
    refine mem_product.mpr ⟨(Polynomial.mem_nthRootsFinset pq _).mpr ?_,
      (Polynomial.mem_nthRootsFinset pq _).mpr ?_⟩
    · change (x^h)^q=1
      rw [← pow_mul,e,ZMod.pow_card_sub_one_eq_one u]
    change ((x+1)^h)^q=1
    rw [← pow_mul,e,ZMod.pow_card_sub_one_eq_one v]
  have mass : (∑ v ∈ bins p q, (fibre h v).card)=p-2 :=
    (card_eq_sum_card_fiberwise loc).symm.trans (count p)
  refine ⟨mass,?_⟩
  have eq (v : Pair p) : (fibre h v).card^2 =
      (fibre h v).card + (fibre h v).offDiag.card := by
    rw [sq,offDiag_card]
    have le : (fibre h v).card≤(fibre h v).card*(fibre h v).card := by
      by_cases w : 0<(fibre h v).card
      · exact Nat.le_mul_of_pos_right _ w
      omega
    omega
  simp only [eq,sum_add_distrib,mass]
  exact Nat.add_le_add le_rfl (crowd ph (bins p q))

theorem single (pq : 0<q) (e : q∣p-1) :
    (p-1)*(fibre ((p-1)/q) ((1,1) : Pair p)).card ≤
      ((p-1)/q)^2+(p-1)*(Nat.sqrt p+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  let k := (p-1)/q
  have pos : 0<k := Nat.div_pos (Nat.le_of_dvd (by omega : 0<p-1) e) pq
  have eq : k*q=p-1 := Nat.div_mul_cancel e
  have a : (1 : ZMod p)∈roots p q := (Polynomial.mem_nthRootsFinset pq _).mpr (one_pow q)
  have j : ((1,1) : Pair p)∈bins p q := mem_product.mpr ⟨a,a⟩
  have sz : (bins p q).card ≤ q^2 := by
    rw [bins,card_product,sq]
    exact Nat.mul_le_mul (Coupled.rootBound _ _) (Coupled.rootBound _ _)
  have ht : q*(k-1)≤p-2 := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q k];omega
  have cap : q^2*(k-1)^2≤(p-2)^2 := by rw [← mul_pow];exact Nat.pow_le_pow_left ht _
  have rt : p-2≤(Nat.sqrt p+1)^2 := (Nat.sub_le p 2).trans (Nat.lt_succ_sqrt' p).le
  obtain ⟨m,t⟩ := moments pos pq eq
  have w := variance (bins p q) (fun v => (fibre k v).card) j sz m t cap rt
  have sub := Nat.mul_le_mul_left (p-1) (show p-2≤p-1 by omega)
  have sqeq : q^2*k^2=(p-1)^2 := by rw [← mul_pow,Nat.mul_comm,eq]
  change (p-1)*(fibre k ((1,1) : Pair p)).card ≤ k^2+_
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pq 2)
  linarith only [Nat.mul_le_mul_left (p-1) w,sqeq,sub]

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Neighbours

import BitRace.Replay.StretchPairedLabels
import BitRace.Replay.StretchPairedSixteenth

/-!
Use a single binary word for the pair x,x+1. The two field coordinates
are not independent. A direct count of simultaneous failures, followed
by a second count of the binary preimages, covers every prime. Soundness
is still the deterministic predecessor test. This reduces the proposed
word count, not the cost of the two long powers or of obtaining labels.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Adjacent

open Finset Labels

variable {n p q : ℕ}

theorem mainTerm (big : 1<n) :
    2304*(∑ q∈keys n,(bad (n-1) q).card)<553*(n-1)^2 := by
  have a := Coupled.oddLoss (m:=n-1) (Q:=odds n) (by omega) (by
    intro q h
    have u := core h
    have := u.1.two_le
    have := Nat.odd_iff.mp u.2.1
    exact ⟨by omega,u.2.1⟩)
  have b := square (m:=n-1) (by decide : 0<16)
  unfold keys
  split
  · rw [sum_insert (apart n)]
    omega
  omega

section Field

variable [Fact p.Prime]

def row (p : ℕ) [Fact p.Prime] (q : ℕ) :=
  Neighbours.fibre ((p-1)/q) ((1,1) : Neighbours.Pair p)

def failures (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  {0,-1} ∪ (keys p).biUnion (row p)

theorem rowBudget (hq : q∈keys p) :
    (p-1)*(row p q).card ≤ (bad (p-1) q).card + (p-1)*(p.sqrt+1) := by
  obtain ⟨pos,d⟩ := divisor hq
  rw [bad,card_product,Coupled.exactFloor pos,← sq]
  exact Neighbours.single pos d

theorem total (p : ℕ) [Fact p.Prime] :
    (p-1)*(failures p).card ≤
      (∑ q∈keys p,(bad (p-1) q).card)+(p-1)*(2+(keys p).card*(p.sqrt+1)) := by
  have z : (failures p).card ≤ 2+∑ q∈keys p,(row p q).card :=
    (card_union_le ({0,-1} : Finset (ZMod p)) ((keys p).biUnion (row p))).trans
      (Nat.add_le_add card_le_two card_biUnion_le)
  have s := sum_le_sum (s:=keys p) (fun _ h => rowBudget h)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at s
  linarith only [s,Nat.mul_le_mul_left (p-1) z]

theorem third (big : 1296≤p) : 3*(failures p).card < p := by
  have hp : Nat.Prime p := Fact.out
  have positive : 0<p-1 := by omega
  have c := allowance (hp.odd_of_ne_two (by omega)) big
  apply Nat.lt_of_mul_lt_mul_left (a:=p-1)
  linarith only [mainTerm hp.one_lt,total p,Nat.mul_le_mul_left (p-1) c,
    Nat.mul_le_mul_left (p-1) (Nat.sub_le p 1),Nat.mul_pos positive hp.pos]

theorem live {x : ZMod p} (good : x∉failures p) : x∈Neighbours.domain p := by
  rw [Neighbours.domain,mem_erase,mem_erase]
  exact ⟨fun e => good (mem_union.mpr (.inl (mem_insert.mpr (.inr (mem_singleton.mpr e))))),
    fun e => good (mem_union.mpr (.inl (mem_insert.mpr (.inl e)))),mem_univ _⟩

theorem escapes {x : ZMod p} (good : x∉failures p) (h : q∈keys p) :
    x^((p-1)/q)≠1 ∨ (x+1)^((p-1)/q)≠1 := by
  by_cases a : x^((p-1)/q)=1
  · right
    intro b
    have collision : Neighbours.key ((p-1)/q) x=((1,1) : Neighbours.Pair p) := Prod.ext a b
    exact good (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨q,h,mem_filter.mpr ⟨live good,collision⟩⟩)))
  exact .inl a

theorem retained (big : 1296≤p) {x : ZMod p} (good : x∉failures p) :
    Sixteenth.gate p (x,x+1)=true := by
  have hp : p.Prime := Fact.out
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨a,b⟩ := Neighbours.live.mp (live good)
  rw [Sixteenth.gate,decide_eq_true_eq,filter_eq_self]
  refine ⟨hp.one_lt,Nat.odd_iff.mp odd,(Turn.primePass hp big).2,
    Relay.full odd (ZMod.pow_card_sub_one_eq_one a),
    Relay.full odd (ZMod.pow_card_sub_one_eq_one b),?_,?_⟩
  · by_cases high : (p-1)%32=0
    · exact .inr (escapes good (q:=16) (by rw [keys,ite_eq_left high];exact mem_insert_self _ _))
    exact .inl high
  intro q hq
  apply escapes good
  unfold keys
  split
  · exact mem_insert_of_mem hq
  exact hq

end Field

section Word

variable [NeZero p]

def shadow (B : Finset (ZMod p)) := B.biUnion Fibres.variants

theorem single (x : ZMod p) :
    (Fibres.variants x).card ≤ 1+if x∈Fibres.twice p then 1 else 0 := by
  split
  · exact card_le_two
  next h => rw [Fibres.alone h,add_zero]

theorem lifted (B : Finset (ZMod p)) :
    (shadow B).card≤2*B.card ∧ (shadow B).card≤B.card+(2^p.size-p) := by
  have t : (shadow B).card ≤ ∑ x∈B,(Fibres.variants x).card := card_biUnion_le
  constructor
  · refine t.trans ((sum_le_sum (s:=B)
      (fun x _ => (show (Fibres.variants x).card≤2 from card_le_two))).trans ?_)
    rw [sum_const,smul_eq_mul,mul_comm]
  refine t.trans ((sum_le_sum (s:=B) (fun x _ => single x)).trans ?_)
  have size : (B.filter (fun x => x∈Fibres.twice p)).card≤2^p.size-p :=
    (card_le_card (show B.filter (fun x => x∈Fibres.twice p) ⊆ Fibres.twice p from
      fun _ h => (mem_filter.mp h).2)).trans (Fibres.overlap p)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  omega

theorem avoid (B : Finset (ZMod p)) (small : 3*B.card<p) :
    ∃ W : Finset (Fin (2^p.size)), 2^p.size<2*W.card ∧ ∀ w∈W,(w.val : ZMod p)∉B := by
  obtain ⟨a,b⟩ := lifted B
  refine ⟨univ \ shadow B,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ (shadow B))
    rw [card_univ,Fintype.card_fin] at h
    have := Nat.lt_size_self p
    omega
  intro w h bad
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨_,bad,Fibres.inBox w⟩)

end Word

def verdict (n a : ℕ) :=
  if n<1296 then decide n.Prime else Sixteenth.gate n ((a : ZMod n),(a : ZMod n)+1)

theorem sound {a : ℕ} (h : verdict n a=true) : n.Prime := by
  unfold verdict at h
  split at h
  · exact of_decide_eq_true h
  exact Sixteenth.sound h

theorem small (hp : p.Prime) (low : p<1296) (a : ℕ) : verdict p a=true := by
  rw [verdict,ite_eq_left low,decide_eq_true_eq]
  exact hp

theorem majority (hp : p.Prime) :
    2^p.size < 2*((univ : Finset (Fin (2^p.size))).filter
      (fun a => verdict p a.val=true)).card := by
  by_cases low : p<1296
  · have all : (univ : Finset (Fin (2^p.size))).filter (fun a => verdict p a.val=true)=univ :=
      filter_eq_self.mpr (fun a _ => small hp low a.val)
    rw [all,card_univ,Fintype.card_fin]
    have := Nat.two_pow_pos p.size
    omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨W,count,good⟩ := avoid (failures p) (third (by omega))
  apply count.trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [verdict,ite_eq_right low]
  exact retained (by omega) (good w h)

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Adjacent

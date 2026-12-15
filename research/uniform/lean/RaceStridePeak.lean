import RaceStrideBarrier

/-! 两个相邻的三位块中，至少有一个块的输入需要足够多的位。
    若显式展开完整八次幂，则从栈高的起落直接计费，允许两栈分摊。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Finset Replay

variable {p : ℕ} {S : Type} {P : Plan S} {z : Bits}

def height (P : Plan S) (p : ℕ) (z : Bits) (i : ℕ) :=
  (track P p z i).1.length+(track P p z i).2.length

theorem slope {i j : ℕ} (h : i≤j) :
    height P p z i+i ≤ height P p z j+j ∧ height P p z j+i ≤ height P p z i+j := by
  have ht := interval P p z i (j-i)
  rw [Nat.add_sub_of_le h] at ht
  obtain ⟨a,b,c,d,x,y,hi,hj,hs⟩ := ht
  simp only [height,hi,hj,List.length_append]
  omega

theorem peak {i j t X : ℕ} (h₁ : i≤t) (h₂ : t≤j) (hi : height P p z i ≤ 3*p.size)
    (hj : height P p z j ≤ 3*p.size) (ht : (X^8).size ≤ height P p z t) :
    i+16*X.size ≤ j+6*p.size+16 := by
  have hm : 8*X.size ≤ (X^8).size+8 := by
    by_cases h : X=0
    · simp [h]
    have hx := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    have hl : 2^(X.size-1)≤X := Nat.lt_size.mp (by omega)
    have hb := Nat.lt_size.mpr (show 2^((X.size-1)*8)≤X^8 by
      rw [pow_mul];exact Nat.pow_le_pow_left hl _)
    omega
  have h := (slope (P:=P) (p:=p) (z:=z) h₁).2
  have h' := (slope (P:=P) (p:=p) (z:=z) h₂).1
  omega

variable {a : Profile p} {c : Choice p} {t : Tree}

theorem atLeast {i j x y : ℕ} (h : i<j) (hj : j≤a.stop) (hg : z ∈ t.good)
    (hr : z ∉ exceptions a c t) {u v : ZMod p} (hu : u ∈ c.weights i)
    (hv : v ∈ c.weights j) (hx : (x:ZMod p)=u*base p z^a.exp i)
    (hy : (y:ZMod p)=v*base p z^a.exp j) :
    a.score i j ≤ max x.size y.size + reserve p.size := by
  obtain ⟨r,hl,he⟩ := Duo.encode (Nat.lt_size_self x)
  obtain ⟨s,hm,hf⟩ := Duo.encode (Nat.lt_size_self y)
  have hh : Link r s (r.length+s.length) := ⟨r,s,[],by simp,by simp,le_rfl⟩
  have hd := distance h hj hg hr hh (Nat.zero_le _) (Nat.zero_le _) hu hv
    (by simpa [word,he] using hx) (by simpa [word,hf] using hy)
  unfold gap at hd
  omega

def thirds {b : ℕ} (hb : 36≤b) : Grid b :=
  regular (by decide : 0<3) (k:=2*cycles b) (by unfold cycles;omega)

def sixths {b : ℕ} (hb : 36≤b) : Grid b :=
  regular (by decide : 0<6) (k:=cycles b) (by unfold cycles;omega)

variable [Fact p.Prime] {hb : 36≤p.size} {h8 : p%8=5}

structure Expanded (P : Plan S) (p : ℕ) [Fact p.Prime] (hb : 36≤p.size) (h8 : p%8=5)
    (c : Choice p) (z : Bits) where
  cut : ℕ → ℕ
  last : cut (2*cycles p.size) ≤ (P.tree p).time z
  low : ∀ i ≤ 2*cycles p.size, height P p z (cut i) ≤ 3*p.size
  raw : ∀ i < 2*cycles p.size, ∀ j, 2*i≤j → j≤2*i+1 →
    ∃ x : ℕ, ∃ u ∈ c.weights j, (x:ZMod p)=u*base p z^(plan hb h8 (thirds hb)).exp j ∧
      ∃ t, cut i≤t ∧ t≤cut (i+1) ∧ (x^8).size ≤ height P p z t

theorem perPair (H : Expanded P p hb h8 c z) (hg : z ∈ (P.tree p).good)
    (hr : z ∉ exceptions (plan hb h8 (thirds hb)) c (P.tree p))
    {i : ℕ} (hi : i<2*cycles p.size) :
    H.cut i+16*gain (sixths hb) (i+1) ≤
      H.cut (i+1)+6*p.size+112+16*reserve p.size := by
  obtain ⟨x,u,hu,hx,t,ht,ht',hx'⟩ := H.raw i hi (2*i) le_rfl (by omega)
  obtain ⟨y,v,hv,hy,s,hs,hs',hy'⟩ := H.raw i hi (2*i+1) (by omega) le_rfl
  have h₁ := peak ht ht' (H.low i hi.le) (H.low (i+1) hi) hx'
  have h₂ := peak hs hs' (H.low i hi.le) (H.low (i+1) hi) hy'
  have hj : 2*i+1 ≤ (plan hb h8 (thirds hb)).stop := by
    change 2*i+1≤2*(2*cycles p.size);omega
  have hd := atLeast (by omega : 2*i<2*i+1) hj hg hr hu hv hx hy
  have hh : 12*cycles p.size+4≤p.size := by unfold cycles;omega
  simp only [gain,sixths,thirds,regular,plan] at hd ⊢
  omega

end BitRace.PlusTrace.Turn.Stride

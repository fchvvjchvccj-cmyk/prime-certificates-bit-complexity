import RaceSix

/-! 两支的提升条件均在模 n 的基环中直接判等。扩域只用于素因子上的证明。 -/
namespace BitRace.PlusTrace.Lift
open Band Prefix

variable {n a s w d r : ℕ}

def index (s r w : ℕ) := 2^s*(3^r*w)
def scale (s r : ℕ) := 2^(s+2)*3^(r+1)
def up (n a s r w : ℕ) := (pair (a : ZMod n) (index s r w)).1
def down (n a s r w : ℕ) := (a : ZMod n)^(index (s+1) r w)

theorem weakOrUp (hp : n.Prime) (hn : n+1 = scale s r*w) (h4 : n%4=3)
    (ha : a = seed (pick n).1) :
    up n a s r w = 0 ∨ (up n a s r w)^2 = 3 := by
  have : Fact n.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have he : n+1=2^(s+2)*(3^(r+1)*w) := by rw [hn,scale,mul_assoc]
  have hg := gate hp he ho (pick_good hp h4)
  rw [← ha,Gate,show 2^s*(3^(r+1)*w)=index s r w*3 by unfold index;rw [pow_succ];ring] at hg
  let L := AlgebraicClosure (ZMod n)
  let A := (a : L)
  let f := algebraMap (ZMod n) L
  have h₂ : (2:L) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := L) (n := 2), Ne, CharP.cast_eq_zero_iff L n]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < n by omega)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4) (by decide : 0 < 2)
  let v := (A+b)/2
  let z := (A-b)/2
  have hv : v*z = 1 := by unfold v z;field_simp;linear_combination -hb
  have hs : v+z=(a:L) := by unfold v z;field_simp;ring
  let i := index s r w
  have hm (j : ℕ) : f (pair (a : ZMod n) j).1 = v^j+z^j := by
    rw [(pair_map f _ _).1,map_natCast,← hs,pair_eq hv]
  have ht : v^(i*3)+z^(i*3)=0 := by rw [← hm];exact (congrArg f hg).trans (map_zero f)
  have hv' : v^i*z^i=1 := by rw [← mul_pow,hv,one_pow]
  rw [pow_mul,pow_mul,triple hv'] at ht
  rcases mul_eq_zero.mp ht with h|h
  · left;apply f.injective;rw [up,hm,map_zero];exact h
  · right;apply f.injective;rw [map_pow,up,hm,map_ofNat];exact sub_eq_zero.mp h

theorem weakOrDown (hp : n.Prime) (hn : n = scale s r*w+1) (h4 : n%4=1) :
    down n (Minus.base n) s r w = -1 ∨
    (down n (Minus.base n) s r w)^2+1 = down n (Minus.base n) s r w := by
  have : Fact n.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mpr (show n%2=1 by omega)
  have ht := euler hp (Minus.base n)
  have he : n/2 = index (s+1) r w*3 := by
    have hh : scale s r*w = 2*(index (s+1) r w*3) := by
      unfold scale index;rw [pow_succ' 2 (s+1),pow_succ 3];ring
    omega
  rw [Minus.good hp ho,Int.cast_neg,Int.cast_one,he,pow_mul] at ht
  let z := down n (Minus.base n) s r w
  have hz : z^3 = -1 := ht.symm
  have hh : (z+1)*(z^2+1-z)=0 := by linear_combination hz
  rcases mul_eq_zero.mp hh with h|h
  · exact Or.inl (eq_neg_of_add_eq_zero_left h)
  · exact Or.inr (sub_eq_zero.mp h)

end BitRace.PlusTrace.Lift

import MultiFork
import MultiCases
import MultiGap

/-! 固定位宽的底数对编码及一条直接由打包种子进入的判素实例。 -/
namespace BitRace.OrbitEnd.Multi.Fork
open EF.Criterion Replay Sweep LucasSweep Credit

variable {n z K N k : ℕ} {A B : List Row}

def packPair (n : ℕ) (v : ℕ × ℕ) := v.1+n*v.2
def words (n : ℕ) (rs : List Row) := (good n (keys rs)).image (packPair n)

theorem decode {v : ℕ × ℕ} {rs : List Row} (hp : n.Prime)
    (m : v ∈ good n (keys rs)) :
    (packPair n v%n,packPair n v/n)=v ∧ packPair n v<n^2 := by
  obtain ⟨x,y⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp m).1
  have hg := (Finset.mem_Ico.mp x).2
  have hh := (Finset.mem_Ico.mp y).2
  unfold packPair
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg,Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt hg,zero_add,sq]
  have t := Nat.mul_le_mul_left n hh
  rw [Nat.mul_succ] at t
  exact ⟨rfl,by omega⟩

theorem fraction (hp : n.Prime) (ho : Odd n) (all : ∀ r ∈ A++B, Valid n r)
    (big : 1 < mass (A++B)) (price : score n (mass (A++B))=true) :
    2^(2*n.size) < 8*(words n (A++B)).card ∧
    ∀ z ∈ words n (A++B), z<2^(2*n.size) ∧ verdict n z A B=true := by
  have eq : (words n (A++B)).card = (good n (keys (A++B))).card := by
    apply Finset.card_image_of_injOn
    intro v hv w hw e
    exact (decode hp hv).1.symm.trans ((congrArg (fun t => (t%n,t/n)) e).trans (decode hp hw).1)
  rw [eq]
  have := hp.two_le
  have pos := Nat.size_pos.mpr hp.pos
  have lo := Nat.lt_size.mp (show n.size-1<n.size by omega)
  have even : 2 ∣ 2^(n.size-1) := dvd_pow_self _ (by have h := Nat.lt_size.mpr (show 2^1 ≤ n from hp.two_le);omega)
  have odd := Nat.odd_iff.mp ho
  have up : 2^n.size ≤ 2*(n-1) := by
    rw [←Nat.sub_add_cancel (show 1≤n.size by omega),pow_succ]
    omega
  constructor
  · rw [mul_comm,pow_mul]
    have h := dense hp all
    nlinarith only [h,Nat.pow_le_pow_left up 2]
  intro z m
  obtain ⟨⟨g,h⟩,mem,rfl⟩ := Finset.mem_image.mp m
  refine ⟨(decode hp mem).2.trans_le ?_,issuePass hp all big price mem⟩
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self n).le _

namespace Sample
open Cases

def left : List Row := [⟨2,0,0⟩,⟨3,1,0⟩]
def right : List Row := [⟨7,0,0⟩,⟨31,0,0⟩]
def packed : ℕ := 40802189296

theorem yes : verdict p packed left right=true := by
  have h : make p packed (left++right) = rows := by
    rw [make,show packed%p=3 by decide,show packed/p=19 by decide]
    rfl
  rw [verdict,h,guardIffBool]
  exact data.2.2.2
where
  guardIffBool : guard p rows=true := by
    apply guardIff.mpr
    exact ⟨⟨by decide,by rw [data.2.1];decide⟩,data.1,by rw [data.2.1];decide +kernel⟩

theorem dynamic (d : Codec 16) (j : Replay.Addr (Place 16 4) ≃ Fin (k+1)) (u a b c : Bits) :
    let eval := fun t => loop (compile j (table d left right 4) false) false t
      (j (active (LucasFork.entry d))) u c (stack (ready d 4 packed p) a) b []
    eval 4020=some (c.isEmpty,[]) ∧ eval 4019=none := by
  have h := compiled d left right j u a b c (by decide : 0<4)
    (by decide : Odd p) (by decide) (by decide : packed < (2^16)^4)
  rw [yes,Bool.true_and] at h
  exact ⟨h.1,h.2.1⟩

theorem wide : bill 16384 16+2=53479620 ∧ bill 16384 19+2=74714160 ∧
    2^(2*131072) ≤ (2^16384:ℕ)^16 ∧ 2^(2*149197) ≤ (2^16384:ℕ)^19 := by
  decide +kernel

end Sample
end BitRace.OrbitEnd.Multi.Fork

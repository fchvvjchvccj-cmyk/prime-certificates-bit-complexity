import RaceFoldTree

/-! w 只数真正抽取的位。g 是编码底数可能额外占用的位数。 -/
namespace BitRace.PlusTrace.Fold
open Solo Finset

def taxBits (b : ℕ) := (16*b-1).size
def cut (b w g : ℕ) := taxBits b+g+(w+g).size

structure Fits (b D w g h : ℕ) : Prop where
  pos : 0<w
  room : (w+g)*2^h < b
  save : (taxBits b+cut b w g*h)*2^h+D ≤ w*2^h

variable {p d w g D h : ℕ} [Fact p.Prime]

theorem Fits.small (hb : 36≤p.size) (hf : Fits p.size D w g h) :
    (2^(w+g))^(2^h)<p := by
  rw [←pow_mul]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by have := hf.room;omega)) (lower hb)

theorem Fits.bound (hb : 36≤p.size) (hf : Fits p.size D w g h) :
    2^(w+g)<p := by
  exact (Nat.le_self_pow (by positivity : (2:ℕ)^h≠0) _).trans_lt (hf.small hb)

theorem rate (hb : 36≤p.size) (hd : 0<d) (hs : d.size≤D) (hf : Fits p.size D w g h)
    (u : ZMod p) (hu : u≠0) (S : Finset ℕ) (sub : S ⊆ Icc 1 (2^(w+g)))
    (bad : ∀ a ∈ S, ((a:ZMod p)*u)^d=1) : scale p*S.card ≤ 2^w := by
  let t := taxBits p.size
  let C := cut p.size w g
  let H := fun a => tau a ≤ 2^C
  have ht : 2*scale p ≤ 2^t := by
    have := Nat.lt_size_self (16*p.size-1)
    unfold t taxBits scale
    omega
  have hr : 2*scale p*(S.filter H).card ≤ 2^w := by
    have hl := scaled h u hu hd (S.filter H) ((filter_subset _ _).trans sub)
      (fun _ ha => show tau _ ≤ 2^C from (mem_filter.mp ha).2)
      (fun a ha => bad a (mem_filter.mp ha).1) (hf.small hb)
    apply (Nat.pow_le_pow_iff_left (by positivity : (2:ℕ)^h≠0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hl).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.size_le.mp hs).le)).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show t*2^h+(C*(h*2^h)+D)=(t+C*h)*2^h+D by ring]
    exact hf.save
  have he : 2*scale p*(S.filter (fun a => ¬H a)).card ≤ 2^w := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^g)
    rw [←pow_add,mul_right_comm, mul_assoc 2 (scale p) (2^g)]
    apply expensive _ ((filter_subset _ _).trans sub)
    intro a ha
    apply le_trans _ (le_of_not_ge (show ¬tau a ≤ 2^C from (mem_filter.mp ha).2))
    unfold C cut
    rw [pow_add,pow_add,←mul_assoc 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) (Nat.lt_size_self (w+g))
  rw [← card_filter_add_card_filter_not H,mul_add]
  rw [mul_assoc] at he hr
  omega

end BitRace.PlusTrace.Fold

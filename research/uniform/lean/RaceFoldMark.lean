import RaceFoldWord

/-! 与低位在前的标记字对接。r 由输入决定，在一次计数中固定。 -/
namespace BitRace.PlusTrace.Fold
open Solo Finset

def mark (w f r i : ℕ) := 8*(2^f*(2^w+i)+r)+3

theorem markCode (w f r : ℕ) (hr : r<2^f) : Code w (f+4) (mark w f r) where
  inj := by
    intro i j he
    unfold mark at he
    have hh : 2^f*(2^w+i)=2^f*(2^w+j) := by omega
    exact Nat.add_left_cancel (Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^f) hh)
  fits := by
    intro i hi
    rw [mem_Icc,mark,←Nat.add_assoc,pow_add,pow_add, mul_comm (2^w)]
    have hh := Nat.mul_le_mul_left (2^f) (show i+1≤2^w from hi)
    rw [mul_add,mul_one] at hh
    rw [mul_add (2^f)]
    omega

variable {p d w f r h D : ℕ} [Fact p.Prime]

theorem marked (hb : 36≤p.size) (hd : 0<d) (hs : d.size+4≤D)
    (hf : Fits p.size D w (f+4) h) (u : ZMod p) (hu : u≠0)
    (hr : r<2^f) (S : Finset ℕ) (sub : S ⊆ range (2^w))
    (bad : ∀ i ∈ S, ((mark w f r i:ZMod p)*u)^12=1 ∨ ((mark w f r i:ZMod p)*u)^d=1) :
    scale p*S.card ≤ 2^w := by
  have he : (d*12).size ≤ D := by
    apply le_trans _ hs
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self d
    omega
  apply mapped hb (Nat.mul_pos hd (by decide)) he hf u hu (markCode w f r hr) S sub
  intro i hi
  rcases bad i hi with h₁ | h₂
  · rw [mul_comm d 12,pow_mul,h₁,one_pow]
  · rw [pow_mul,h₂,one_pow]

theorem rewrite (hb : 36≤p.size) (hd : 0<d) (hs : d.size+4≤D)
    (hf : Fits p.size D w (f+4) h) (u : ZMod p) (hu : u≠0)
    (hr : r<2^f) (T : Finset ℕ) (sub : T ⊆ range (2^(w+f)))
    (bad : ∀ j ∈ T, ((mark w f r (j/2^f):ZMod p)*u)^12=1 ∨
      ((mark w f r (j/2^f):ZMod p)*u)^d=1) :
    scale p*T.card ≤ 2^(w+f) := by
  let S := T.image (fun j => j/2^f)
  apply discard (S:=S) f _ T (fun j hj => mem_image_of_mem _ hj)
  apply marked hb hd hs hf u hu hr
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<(2:ℕ)^f)).mpr
    rw [←pow_add]
    exact mem_range.mp (sub hj)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact bad j hj

end BitRace.PlusTrace.Fold

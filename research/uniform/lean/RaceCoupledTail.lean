import RaceCoupledMean

/-! 带最初种子时的非空性、长度和可靠性归约。 -/
namespace BitRace.Replay.Composite.Clock.Seeded
open Columns ForceLoop
variable {Q : Type} (P : Core Q wide) (enc : Codec) (sel : Select)

theorem size (b : ℕ) (v z u : Bits) (xs : List (Row wide)) (hv : v.length<16384)
    (len : (v.length+u.length)/16384+1+xs.length=cols b) (c : Bits)
    (ok : (feed P enc sel v z xs u).accept c=true) :
    12≤c.length ∧ c.length≤u.length+12+288*cols b := by
  induction u generalizing v z xs c with
  | nil =>
    have l : (enc v z::xs).length=cols b := by simp at len;rw [List.length_cons];omega
    rw [feed,Tree.accept,keep] at ok
    obtain ⟨i,a,_,hi,e,t⟩ := extract ok
    rw [body,l,preserve] at t
    have y := t.2.trans (Nat.mul_le_mul_right (18*cols b) (range_pick i hi).2)
    rw [List.length_nil];omega
  | cons d u ih =>
    let f := fun x => if v.length+1<16384 then feed P enc sel (d::v) (x::z) xs u
      else pad (wide+1) (feed P enc sel [] [] (enc (d::v) (x::z)::xs) u)
    have h (x : Bool) (w : Bits) (hit : (f x).accept w=true) :
        12≤w.length ∧ w.length≤u.length+12+288*cols b := by
      rw [List.length_cons] at len
      unfold f at hit
      split at hit
      · rename_i a
        exact ih (d::v) (x::z) xs a (by rw [List.length_cons];omega) w hit
      · rw [keep] at hit
        exact ih [] [] (enc (d::v) (x::z)::xs) (by simp)
          (by rw [List.length_cons,List.length_nil];omega) w hit
    rw [feed,Tree.accept] at ok
    change (if sel v.length then Tree.fork (f false) (f true) else f false).accept c=true at ok
    rw [List.length_cons]
    split at ok
    · cases c with
      | nil => contradiction
      | cons x w =>
        have a := h x w (by cases x <;> exact ok)
        rw [List.length_cons];omega
    · have a := h false c ok;omega

theorem sufficient [Fintype Q] {b₀ : ℕ} (big : 2097152 ≤ b₀)
    (safe : ∀ n z, ((plan P enc sel).tree n).accept z=true → n.Prime)
    (small : ∀ p : ℕ, p.Prime → p.size < b₀ → ∃ z, ((plan P enc sel).tree p).accept z=true)
    (low : ∀ p : ℕ, p.Prime → b₀ ≤ p.size → Cheap P enc sel p) : D3.Frozen := by
  apply reduce P enc sel big _ low
  constructor
  · intro p hp
    by_cases e : p.size < b₀
    · exact small p hp e
    have a := pays P enc sel (big.trans (le_of_not_gt e)) (low p hp (le_of_not_gt e))
    let t := (plan P enc sel).tree p
    have pos : 0 ≤ average t := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (EF.weight_pos _).le (Nat.cast_nonneg _)
    have m : 0<t.mass := pos_of_mul_pos_right (pos.trans_lt a) (Nat.cast_nonneg _)
    by_contra! miss
    have no : t.good = ∅ := by
      ext z
      have hx : t.accept z≠true := miss z
      simp [Tree.good,hx]
    simp [Tree.mass,no] at m
  · intro n c hc
    have hn := safe n c hc
    obtain ⟨l,h⟩ := size P enc sel n.size [true] [false] n.bits [] (by decide)
      (by rw [Nat.size_eq_bits_len,List.length_singleton,List.length_nil,cols];omega) c hc
    rw [Nat.size_eq_bits_len] at h
    refine ⟨hn,by omega,?_⟩
    have b : 2 ≤ n.size := Nat.lt_size.mpr hn.two_le
    unfold cols at h
    unfold budget
    nlinarith [show 288*((n.size+16385)/16384) ≤ 288+144*n.size by omega]
end BitRace.Replay.Composite.Clock.Seeded

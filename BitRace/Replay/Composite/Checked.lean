import BitRace.Replay.Composite.Prelude

namespace BitRace.Replay.Composite.Radix.Pre

open BitRace.Replay.Composite.Affine Columns

variable {B : ℕ} [NeZero B] {n N k f : ℕ}

def output (n f : ℕ) := if (n-1)%f = 0 then result f ((n-1)/f) else false

def passes (k n f : ℕ) := 3*k+2 + if (n-1)%f = 0 then trips k f ((n-1)/f) else 1

theorem identity (hn : 0 < n) (hr : (n-1)%f = 0) : n = f*((n-1)/f)+1 := by
  have := Nat.div_add_mod (n-1) f
  omega

theorem sound (hn : 0 < n) (hf : 0 < f) (hit : output n f = true) : ¬ n.Prime := by
  unfold output at hit
  split at hit
  · exact (hit_sound hf (identity hn ‹_›) (Digits.test_iff.mp hit)).2
  · contradiction

theorem step {q : Stage B} {x y : Vec R} {v : Option (Stage B)}
    (hx : Fits N x) (hy : Fits N y) (he : ∀ t, eval q x (.inl t) = y t)
    (hj : next q (fun i => eval q x i / 2^N) = v) :
    Step (machine B) N q x v y := by
  refine ⟨hx,?_,fun t => ?_⟩
  · simp only [val]
    exact hj
  · rw [val,he]
    exact Int.emod_eq_of_lt (hy t).1 (hy t).2

theorem preliminary (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (hl : f < n) (h : Valid N f ((n-1)/f)) :
    Path (machine B) N (true,.init) (save n (input f 0)) (3*k+2)
      (false,if (n-1)%f = 0 then .init else .clear false) (save n (input f ((n-1)/f))) := by
  have h₀ : 0 < 2^N := by positivity
  have hw : n-1 < 2^N := by omega
  have dv : Room N f 0 0 0 (n-1) .div := ⟨h.hf,h.fit,h₀,h₀,h₀,hw,by simp⟩
  have h₁ : Step (machine B) N (true,.init) (save n (input f 0))
      (some (true,.read .div)) (save n (frame f 0 0 0 (n-1) 1 0 0)) := by
    apply step (fits_save hn (fits h.fit h₀ h₀ h₀ h₀ h₀ h₀ h₀))
      (fits_save hn (fits h.fit h₀ h₀ h₀ hw h.one h₀ h₀)) _ rfl
    rintro (_|t)
    · rfl
    cases t <;> simp [eval,special,initial,save,frame,Nat.cast_sub (by omega : 1 ≤ n)]
  have h₂ : Step (machine B) N (true,.endOf .div)
      (save n (frame f 0 0 0 0 0 ((n-1)/f) ((n-1)%f)))
      (some (false,if (n-1)%f = 0 then .init else .clear false)) (save n (input f ((n-1)/f))) := by
    apply step (fits_save hn (dv.store h₀ h₀ le_rfl)) (fits_save hn h.start)
    · rintro (_|t)
      · rfl
      cases t <;> rfl
    · simp only [next,special,↓reduceIte,eval,save,frame,pos_iff,neg_nonneg,rest]
      split <;> split <;> first | rfl | omega
  rw [show 3*k+2 = (3*k+(0+1))+1 by omega]
  exact .cons h₁ ((divide hn hb hk he dv).join (.cons h₂ (.refl _ _)))

theorem path (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (hl : f < n) (h : Valid N f ((n-1)/f)) :
    ∃ x, Path (machine B) N (true,.init) (save n (input f 0)) (passes k n f-1)
      (false,.clear (output n f)) x ∧ Step (machine B) N (false,.clear (output n f)) x
        none (save n (input f ((n-1)/f))) := by
  have hp := preliminary hb hk he hn hl h
  by_cases hr : (n-1)%f = 0
  · rw [ite_eq_left hr] at hp
    obtain ⟨x,hx,hc⟩ := upto_clear hb hk he h
    have ht : 1 ≤ trips k f ((n-1)/f) := by unfold trips; split <;> omega
    simp only [passes,output,hr,↓reduceIte]
    rw [show 3*k+2+trips k f ((n-1)/f)-1 = 3*k+2+(trips k f ((n-1)/f)-1) by omega]
    exact ⟨_,hp.join (copy_path hn hx),copy_step hn (b := false) rfl hc⟩
  · rw [ite_eq_right hr] at hp
    simp only [passes,output,hr,↓reduceIte,Nat.add_sub_cancel]
    exact ⟨_,hp,copy_step hn (b := false) rfl (terminal h false h.start rfl rfl)⟩

end BitRace.Replay.Composite.Radix.Pre

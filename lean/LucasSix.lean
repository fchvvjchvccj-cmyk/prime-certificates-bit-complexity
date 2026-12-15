import LucasFive

/-! 完整保留第六列的对照机。地址下界只针对这个表示，不限制其他压缩算法。 -/
namespace BitRace.EF.Criterion.LucasSix

open Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasLive (Payload)
open LucasFive (Old)
open LucasWatch (Small)

variable {K : ℕ}

abbrev Six (K : ℕ) := Col K × Payload K

def run (d : Codec K) (m : Mode) (dir : Bool) : Rule (Six K) (bits K) := fun p c =>
  let y := LucasLive.run d m dir p.2 c
  ((p.1,y.1),y.2)

private theorem carry (d : Codec K) (m : Mode) (dir : Bool) (z : Col K)
    (p : Payload K) (l : List (Col K)) :
    walk (run d m dir) (z,p) l =
      let v := walk (LucasLive.run d m dir) p l
      ((z,v.1),v.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih => simp only [walk,run,ih]

abbrev six (K : ℕ) : LucasPhase.Driver K where
  len := 6
  Payload := Six K
  beginAt d m l q := (l.getLast?.getD (d (0,0,0,false)),LucasLive.beginAt d m l.dropLast q)
  run := run
  unload d m p := LucasLive.unloadMore [p.1] d m p.2
  correct := by
    rintro d m l ⟨s,w⟩ r hl (rfl : w = _)
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨i,_|⟨j,_|⟨z,_|⟨u,l⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [both,carry]
    exact LucasLive.simulateMore [z] d m a b c i j s r

private theorem states (K : ℕ) :
    let A := Fintype.card (Core K)
    let C := Fintype.card (Col K)
    Fintype.card (LucasPair.State K) ≤ A*(1+((A+1)+(C*(A+1)+C))) := by
  let f : LucasPair.State K →
      Core K × (Unit ⊕ Option (Core K) ⊕ (Col K × Option (Core K)) ⊕ Col K)
    | .plain p => (p,.inl ())
    | .start p q => (p,.inr (.inl q))
    | .lag p a q => (p,.inr (.inr (.inl (a,q))))
    | .rev p a => (p,.inr (.inr (.inr a)))
  have hf : Function.Injective f := by
    intro x y
    cases x <;> cases y <;> simp [f]
  simpa only [Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_option] using
    Fintype.card_le_of_injective f hf

private theorem compare (B : ℕ) (hb : 32 ≤ B) :
    let A := 8*B^4
    let C := 2*B^3
    let T := 2*B^2
    C*(T*(A*(1+((A+1)+(C*(A+1)+C)))) + 3*C^2*A) ≤
      4*(C^3*(2*T*C*(2*B)*2*B)) := by
  have h (i : ℕ) (hi : i ≤ 15) : 32*B^i ≤ B^16 := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hb).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  dsimp only
  linarith only [h 9 (by decide),h 12 (by decide),h 13 (by decide),Nat.zero_le (B^16)]

theorem relative (hk : 5 ≤ K) : Fintype.card (Old K) ≤ 4*Fintype.card (Payload K) := by
  let C := Fintype.card (Col K)
  let A := Fintype.card (Core K)
  let T := Fintype.card (LucasThin.Thin K)
  let Z := Fintype.card (Look K)
  let W := Fintype.card (Small K)
  have slots := LucasStates.two K
  rw [← LucasPacking.columns] at slots
  have cap : Fintype.card (Old K) ≤
      C*((T*(A*(1+((A+1)+(C*(A+1)+C)))) + 3*C^2*A)*Z)*W := by
    change Fintype.card ((Col K × LucasThin.Stored K) × Small K) ≤ _
    unfold LucasThin.Stored
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_prod (LucasCache.Slot K 2) (Core K)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (states K)) (Nat.mul_le_mul_right _ slots))))
  have low : C^3*(2*T*C*(2*2^K)*2*2^K)*Z*W ≤ Fintype.card (Payload K) := by
    unfold Payload LucasLive.Extra LucasLive.Phase
    rw [Fintype.card_prod,Fintype.card_sum]
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    simp only [LucasLive.Rear,C,T,Z,W,Look,Fintype.card_prod,Fintype.card_bool,
      Digit,Fintype.card_fin]
    exact le_of_eq (by ring)
  apply cap.trans
  apply le_trans _ (Nat.mul_le_mul_left 4 low)
  have e : C = 2*(2^K)^3 := by
    rw [show C = _ from LucasPacking.columns K,bits,pow_succ,mul_comm 3 K,pow_mul,mul_comm]
  have t : T = 2*(2^K)^2 := by
    rw [show T = _ from LucasStates.thin_size K,pow_succ,mul_comm 2 K,pow_mul,mul_comm]
  rw [e,t,show A = _ from LucasPacking.cores K]
  have g := compare (2^K) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  dsimp only at g
  linarith only [Nat.mul_le_mul_right W (Nat.mul_le_mul_right Z g)]

/-- 直接扩列至少超出旧三列载荷预算 3K-1 位。 -/
theorem excess (hk : 5 ≤ K) :
    2^(3*K-1)*Fintype.card (Old K) ≤ Fintype.card (Six K) := by
  rw [Fintype.card_prod (Col K) (Payload K),LucasPacking.columns]
  change _ ≤ 2^(3*K+1) * Fintype.card (Payload K)
  apply le_trans (Nat.mul_le_mul_left _ (relative hk))
  rw [← mul_assoc,show 4 = 2^2 by decide,← pow_add,show 3*K-1+2 = 3*K+1 by omega]

theorem window (L : ℕ) :
    166318246 + 2064460 + L + LucasCache.total 16384 6 9 L + 1 ≤ 11453802336 + 49153 ↔
      L ≤ 4251 := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals norm_num [cost,bits]; omega

end BitRace.EF.Criterion.LucasSix

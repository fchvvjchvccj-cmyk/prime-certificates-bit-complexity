import BitRace.Replay.StretchPairedRefit

/-!
Control-table size, not running time. The accounting includes the variable
length of each buffer, control tags and counters, all products and branches,
and the emit and finish sites introduced by the concrete replay numbering.
This counts every address, including unreachable combinations.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Atlas

open Replay Fintype

variable {m K : ℕ} {Q : Type}

def stamp : Bits → ℕ
  | [] => 1
  | b::s => b.toNat+2*stamp s

theorem interval (s : Bits) : 0<stamp s ∧ stamp s<2^(s.length+1) := by
  induction s with
  | nil => exact ⟨by decide,by decide⟩
  | cons b s ih =>
    rw [stamp,List.length_cons,pow_succ' 2 (s.length+1)]
    have := Bool.toNat_lt b
    omega

theorem unique : Function.Injective stamp := by
  intro s
  induction s with
  | nil =>
    intro l h
    cases l with
    | nil => rfl
    | cons b t =>
      rw [stamp,stamp] at h
      have := (interval t).1
      omega
  | cons b s ih =>
    intro l h
    cases l with
    | nil =>
      rw [stamp,stamp] at h
      have := (interval s).1
      omega
    | cons c t =>
      simp only [stamp] at h
      have := Bool.toNat_lt b
      have := Bool.toNat_lt c
      have eq : b=c := by cases b <;> cases c <;> simp at h ⊢ <;> omega
      rw [eq,ih (show stamp s=stamp t by omega)]

abbrev Tag (m : ℕ) := Fin 8 ⊕ Buffer m ⊕ (Bool × Buffer m) ⊕
  Fin m ⊕ Fin (m+1) ⊕ (Fin (m+1) × Bool)

def tag : Trim.PC Q m m → Q × Tag m
  | .entry q => (q,.inl 0)
  | .scan q => (q,.inl 1)
  | .tag q => (q,.inl 2)
  | .turn q => (q,.inl 3)
  | .pop q false => (q,.inl 4)
  | .pop q true => (q,.inl 5)
  | .flag q false => (q,.inl 6)
  | .flag q true => (q,.inl 7)
  | .pull q r => (q,.inr (.inl r))
  | .send q b r => (q,.inr (.inr (.inl (b,r))))
  | .drop q i => (q,.inr (.inr (.inr (.inl i))))
  | .take q i => (q,.inr (.inr (.inr (.inr (.inl i)))))
  | .give q i b => (q,.inr (.inr (.inr (.inr (.inr (i,b))))))

def untag : Q × Tag m → Trim.PC Q m m
  | (q,.inl j) => match j.val with
    | 0 => .entry q
    | 1 => .scan q
    | 2 => .tag q
    | 3 => .turn q
    | 4 => .pop q false
    | 5 => .pop q true
    | 6 => .flag q false
    | _ => .flag q true
  | (q,.inr (.inl r)) => .pull q r
  | (q,.inr (.inr (.inl (b,r)))) => .send q b r
  | (q,.inr (.inr (.inr (.inl i)))) => .drop q i
  | (q,.inr (.inr (.inr (.inr (.inl i))))) => .take q i
  | (q,.inr (.inr (.inr (.inr (.inr (i,b)))))) => .give q i b

theorem preserved : Function.LeftInverse (untag (Q:=Q) (m:=m)) tag := by
  intro p
  cases p with
  | pop q b => cases b <;> rfl
  | flag q b => cases b <;> rfl
  | _ => rfl

noncomputable section

local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype

theorem buffers (m : ℕ) : card (Buffer m) ≤ 2^(m+1) := by
  let f : Buffer m → Fin (2^(m+1)) := fun s =>
    ⟨stamp s.val,(interval s.val).2.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.succ_le_succ s.property))⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (unique (congrArg Fin.val eq))
  exact (card_le_of_injective f inj).trans_eq (card_fin _)

theorem tags (m : ℕ) : card (Tag m) ≤ 10*2^(m+1) := by
  simp only [Tag,card_sum,card_fin,card_prod,card_bool]
  have t := buffers m
  have a : m<2^m := Nat.lt_two_pow_self
  rw [pow_succ] at t ⊢
  omega

theorem pcs (Q : Type) [Fintype Q] (K : ℕ) :
    card (Trim.PC Q (5*K+1) (5*K+1)) ≤ card Q*(40*(2^K)^5) := by
  have c := card_le_of_injective (tag (Q:=Q) (m:=5*K+1)) preserved.injective
  rw [card_prod] at c
  apply c.trans
  apply Nat.mul_le_mul_left
  apply (tags (5*K+1)).trans_eq
  rw [pow_succ,pow_succ,mul_comm 5 K,pow_mul]
  ring

end

theorem gauges (K : ℕ) :
    card (ReadSigns.PC K) ≤ 1440*(2^K)^5 ∧
    card (Lathe.Prep K) ≤ 80*(2^K)^6 ∧
    card (Refit.Rotor K) ≤ 6400*(2^K)^13 := by
  have read := pcs ReadSigns.State K
  have prep := pcs (Lathe.Ready K) K
  have gear := pcs (Prune.Register K) K
  have a : card ReadSigns.State=36 := by
    simp only [ReadSigns.State,ReadSigns.Tag,card_prod,card_bool,card_option]
  have b : card (Lathe.Ready K)=2^K*2 := by
    simp only [Lathe.Ready,Block,card_prod,card_fin,card_bool]
  rw [a] at read
  rw [b] at prep
  exact ⟨read.trans_eq (by ring),prep.trans_eq (by ring),
    (gear.trans (Nat.mul_le_mul_right _ (Prune.registers K))).trans_eq (by ring)⟩

theorem site (K : ℕ) : card (Refit.Site K) ≤ 19360*(2^K)^15 := by
  obtain ⟨_,prep,gear⟩ := gauges K
  have pos := Nat.two_pow_pos K
  have l : 2^K*(2*2^K+1) ≤ 3*(2^K)^2 := by
    linarith only [Nat.mul_le_mul_left (2^K) pos]
  have a := Nat.mul_le_mul l gear
  have b := Nat.pow_le_pow_right pos (show 6≤15 by decide)
  simp only [Refit.Site,Block,Horner.Guess,card_sum,card_prod,card_fin,card_bool,card_option]
  linarith only [a,b,prep]

abbrev Machine (R T : Type) :=
  ((R ⊕ (Bool × ((Fin 3 × T) ⊕ (Fin 3 × T) ⊕ R))) ⊕ R) ⊕ Bool

theorem overhead (R T : Type) [Fintype R] [Fintype T] :
    card (Replay.Addr (Machine R T)) = 12*card R+36*card T+8 := by
  simp only [Replay.Addr,Machine,card_sum,card_prod,card_fin,card_bool]
  ring

theorem addresses (K : ℕ) (R T : Type) [Fintype R] [Fintype T]
    (a : card R ≤ 1440*(2^K)^5) (b : card T ≤ 19360*(2^K)^15)
    (k : ℕ) (π : Replay.Addr (Machine R T) ≃ Fin (k+1)) : k+1 ≤ 2^(15*K+20) := by
  have c := Nat.pow_le_pow_right (Nat.two_pow_pos K) (show 5≤15 by decide)
  have d := Nat.one_le_pow 15 _ (Nat.two_pow_pos K)
  rw [← card_fin (k+1),← card_congr π]
  rw [overhead,pow_add,mul_comm 15 K,pow_mul,show (2:ℕ)^20=1048576 by decide]
  linarith only [a,b,c,d]

theorem numbered (e : Gearbox.Wire K) (high : Bool) :
    ∃ k : ℕ, ∃ π : Replay.Addr (Refit.Control K) ≃ Fin (k+1),
      π (active (Refit.entry K high))=0 ∧ k+1≤2^(15*K+20) ∧
      ∀ v : Bool,
        (compile π (Refit.code e) true (π (Replay.active (.inr v : Refit.Control K)))).1=0 ∧
        compile π (Refit.code e) false (π (Replay.active (.inr v : Refit.Control K)))=
          (2,false,fun t => π (Replay.finish (v && t.isNone))) ∧
        compile π (Refit.code e) false (π (Replay.finish v))=(0,v,fun _ => π (Replay.finish v)) := by
  obtain ⟨k,π,h⟩ := Replay.addresses (Refit.entry K high)
  refine ⟨k,π,h,?_,?_⟩
  · exact addresses K (ReadSigns.PC K) (Refit.Site K) (gauges K).1 (site K) k π
  intro v
  rw [compile_at,compile_at,compile_at]
  exact ⟨rfl,rfl,rfl⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Atlas

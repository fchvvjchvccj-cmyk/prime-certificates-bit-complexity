import BitRace.Replay.StretchQuickGate

/-! Standalone access to the arithmetic lane. No assumption on the
external convolution or square programs. The input and the output each
hold two full copies of the sample, with the modulus in slot three. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay

variable {K J n x : ℕ}

abbrev Cell (K : ℕ) := Block K × Block K × Block K × Block K × Bool
abbrev Base (K : ℕ) := Cell K ≃ Column (4*K+1)
abbrev EndCap (K : ℕ) := Column (4*K+1) × Block K ≃ Column (5*K+1)

/-- Moves the old tag after the appended lane, entirely within one fixed column. -/
def bundle (e : Base K) (d : EndCap K) : Wire K where
  toFun z := d (e (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.2),z.2.2.2.2.1)
  invFun z :=
    let p := d.symm z
    let r := e.symm p.1
    (r.1,r.2.1,r.2.2.1,r.2.2.2.1,p.2,r.2.2.2.2)
  left_inv := by rintro ⟨a,b,c,f,g,h⟩;simp
  right_inv := by
    intro z
    obtain ⟨⟨p,t⟩,rfl⟩ := d.surjective z
    obtain ⟨⟨a,b,c,f,g⟩,rfl⟩ := e.surjective p
    simp

def write (u : Wire K) (r s : Block K) : Column (5*K+1) :=
  u (low K 0,low K 0,r,s,s,false)

def fmt (u : Wire K) : Trim.Format K (5*K+1) (5*K+1) where
  read := fun c => (u.symm c).2.2.1
  write := write u

def kit (u : Wire K) : Adapter Unit K (5*K+1) (5*K+1) where
  pro := {
    read := fun c => ((u.symm c).2.2.1,(u.symm c).2.2.2.2.1)
    write := fun f g n a b => u (f (),g (),n,low K a.toNat,low K 0,b) }
  raw := fmt u
  out := fmt u
  same := rfl
  load := by intros;simp [fmt]

def ready (u : Wire K) (J n x : ℕ) := rows u J 0 0 n x x 0

theorem format (u : Wire K) (J n x : ℕ) :
    Trim.frame (kit u).raw J n x=ready u J n x := by
  unfold ready
  induction J generalizing n x with
  | zero => rfl
  | succ J ih =>
    rw [Trim.frame,rows,Nat.zero_div,Nat.zero_div,ih]
    rfl

theorem access (u : Wire K) (J n x : ℕ) :
    Source (kit u).pro J n x (Trim.frame (kit u).raw J n x) := by
  induction J generalizing n x with
  | zero => exact .nil n x
  | succ J ih =>
    rw [Trim.frame]
    exact .cons (by simp [kit,fmt,write]) (ih _ _)

theorem unravel (e : Base K) (d : EndCap K) (J n x : ℕ) :
    ready (bundle e d) (J+1) n x =
      d (e (low K 0,low K 0,low K n,low K x,false),low K x) ::
        ready (bundle e d) J (n/2^K) (x/2^K) := by
  rw [ready, rows,Nat.zero_div,Nat.zero_div]
  rfl

end BitRace.PowerClass.Stretch.Sparse.Descend.Door

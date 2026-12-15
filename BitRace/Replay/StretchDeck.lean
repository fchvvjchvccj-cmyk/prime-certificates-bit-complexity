import BitRace.Replay.StretchGcdPrice

/-! Two signed lanes, the untouched modulus and one progress bit.
The spare lanes are zero. The coding functions are total even off the
balanced-digit invariant. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend
open Wheel

variable {K J : ℕ}

abbrev Header (K : ℕ) := Block K × Bool

def stamp (K n p : ℕ) : Header K := (low K n,bit p)

def signed (K : ℕ) (x : ℤ) : Block K := low K (x+((2:ℤ)^K)/2).toNat

def unsign (d : Block K) : ℤ := d.val - ((2:ℤ)^K)/2

theorem unbot (K : ℕ) (x : ℤ) : unsign (signed K (bot (2^K) x))=bot (2^K) x := by
  have hb : 0<(2:ℤ)^K := by positivity
  have lo := Int.emod_nonneg (x+2^K/2) hb.ne'
  have hi := Int.emod_lt_of_pos (x+2^K/2) hb
  unfold unsign signed low bot
  rw [sub_add_cancel]
  dsimp
  rw [Int.toNat_of_nonneg lo,Int.emod_emod]

def label (K : ℕ) (d : Duo) (h : Header K) : Lane K :=
  (signed K d.x,signed K d.y,low K 0,h.1,low K 0,h.2)

def extract (l : Lane K) : Duo := ⟨unsign l.1,unsign l.2.1⟩
def readHead (l : Lane K) : Header K := (l.2.2.2.1,l.2.2.2.2.2)

theorem read_label (a : Duo) (h : Header K) :
    extract (label K (lowPair (2^K) a) h)=lowPair (2^K) a := by
  simp only [extract,label,lowPair,unbot]

def deck (e : Wire K) : List Duo → ℕ → ℕ → List (Column (5*K+1))
  | [], _, _ => []
  | d::ds,n,p => e (label K d (stamp K n p)) :: deck e ds (n/2^K) (p/2)

def bed (e : Wire K) (J : ℕ) (a : Duo) (n p : ℕ) :=
  deck e (digits (2^K) J a) n p

theorem size_bed (e : Wire K) (J : ℕ) (a : Duo) (n p : ℕ) :
    (bed e J a n p).length=J := by
  unfold bed
  induction J generalizing a n p <;> simp_all only [digits,deck,List.length_nil,List.length_cons]

end BitRace.PowerClass.Stretch.Sparse.Descend

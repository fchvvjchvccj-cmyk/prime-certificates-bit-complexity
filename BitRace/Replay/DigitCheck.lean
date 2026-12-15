import BitRace.Replay.DigitPoly
import BitRace.Replay.DigitBand

/-! Direct integer test once the local divisor condition is known. -/
namespace BitRace.DigitClass
open Polynomial Finset ClassBox
variable {n F D E B s d x m : ℕ} {t : ℤ} {P : ℤ[X]} {S : Finset ℕ}

def Sweep (n F : ℕ) (P : ℤ[X]) (d m : ℕ) (S : Finset ℕ) : Prop :=
  Band P d 0 m S ∧ ClassBox.Clean n F P S

theorem Sweep.no (h : Sweep n F P d m S) (deg : P.natDegree ≤ d)
    (xp : 0 < x) (le : x ≤ m) (root : P.IsRoot (x:ℤ))
    (dv : (F*x+1) ∣ n) (low : (F*x+1)^2 ≤ n) : False :=
  h.2 x (h.1.hit deg (Nat.zero_le _) le root) xp low root dv

structure ListData where
  D : ℕ
  E : ℕ
  B : ℕ
  s : ℕ
  t : ℤ
  flat : Finset ℕ
  left : Finset ℕ
  right : Finset ℕ

def Check (n F : ℕ) (W : ListData) : Prop :=
  Form n F W.D W.E ∧ Room F W.E W.B ∧ Near F W.D (2*W.B) W.s W.t ∧
  Sweep n F (quad W.D W.E) 2 W.D W.flat ∧
  Sweep n F (cube F W.D W.E W.s W.t 0) 3 W.B W.left ∧
  Sweep n F (cube F W.D W.E W.s W.t F) 3 W.B W.right

variable {W : ListData}

theorem Check.prime (h : Check n F W) (two : 2 ≤ n)
    (localDiv : ShortSeeds.Fourth.Common n F) : n.Prime := by
  obtain ⟨fm,room,nearby,q,a,b⟩ := h
  have pos : 0 < F := by have := fm.2;omega
  by_contra bad
  obtain ⟨x,y,k,rep,dv,low⟩ := factors two fm localDiv bad
  rcases cases_three rep room nearby with ⟨le,root⟩|⟨le,root⟩
  · exact q.no (quad_deg _ _).2 rep.xpos le root dv low
  rcases root with hit|hit
  · exact a.no (cube_deg pos nearby.1 _ _ _ _).2 rep.xpos le.le hit dv low
  · exact b.no (cube_deg pos nearby.1 _ _ _ _).2 rep.xpos le.le hit dv low

theorem for_prime (hp : n.Prime) (fm : Form n F D E) (room : Room F E B)
    (a : Near F D (2*B) s t) :
    ∃ U V W, Check n F ⟨D,E,B,s,t,U,V,W⟩ := by
  have fp : 0 < F := by have := fm.2;omega
  have q := quad_deg D E
  have c := cube_deg fp a.1 D E t 0
  have z := cube_deg fp a.1 D E t F
  obtain ⟨U,u⟩ := compact q.1 q.2 (Nat.zero_le D)
  obtain ⟨V,v⟩ := compact c.1 c.2 (Nat.zero_le B)
  obtain ⟨W,w⟩ := compact z.1 z.2 (Nat.zero_le B)
  exact ⟨U,V,W,fm,room,a,⟨u,swept hp fp _ _⟩,⟨v,swept hp fp _ _⟩,w,swept hp fp _ _⟩

theorem exists_check (hp : n.Prime) (fm : Form n F D E) (room : Room F E B) :
    ∃ W, Check n F W := by
  obtain ⟨s,t,h⟩ := near (by have := fm.2;omega : 0 < F)
    (by have := room.1;omega : 0 < 2*B) D
  obtain ⟨U,V,W,ok⟩ := for_prime hp fm room h
  exact ⟨_,ok⟩

theorem Check.points (h : Check n F W) :
    W.flat.card+W.left.card+W.right.card ≤ 21 := by
  obtain ⟨_,_,_,q,a,b⟩ := h
  have q' := q.1.1
  have a' := a.1.1
  have b' := b.1.1
  obtain ⟨x,y⟩ := counts
  omega

noncomputable def options (F : ℕ) (W : ListData) :=
  (quad W.D W.E).roots.toFinset ∪ (cube F W.D W.E W.s W.t 0).roots.toFinset ∪
  (cube F W.D W.E W.s W.t F).roots.toFinset

theorem short (deg : P.natDegree ≤ d) : P.roots.toFinset.card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' P).trans deg)

theorem eight (pos : 0 < F) (active : 0 < W.s) : (options F W).card ≤ 8 :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (short (quad_deg _ _).2)
      (short (cube_deg pos active _ _ _ _).2)))
    (short (cube_deg pos active _ _ _ _).2))

end BitRace.DigitClass

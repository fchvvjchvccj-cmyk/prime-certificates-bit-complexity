import tools.e3.TwinMatrix
namespace BitRace.Replay.Composite.TwinTape
open Columns Clock
noncomputable section
set_option exponentiation.threshold 16384
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2000000

structure Cell where
  n : I := small 0
  x : I := small 0
  z : I := small 0
  u : I := small 0
  y : I := small 0
  a : I := small 0
  b : I := small 0
  first : Bool := false
  last : Bool := false
  hole : Bool := false
  token : Bool := false
  src : Bool := false
  present : Bool := false

instance : Fintype Cell := by
  let f := fun v : Cell =>
    ((v.n,v.x,v.z,v.u),(v.y,v.a,v.b),(v.first,v.last,v.hole),(v.token,v.src,v.present))
  have h : Function.Injective f := by
    rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    simp only [f,Prod.mk.injEq,Cell.mk.injEq]
    tauto
  exact Fintype.ofInjective f h

abbrev Page := (Fin 9 → Fin (2^K)) × Bool × Bool
def digit (x : I) : Fin (2^K) := ⟨x.val.toNat % 2^K,Nat.mod_lt _ (by positivity)⟩
def flags (v : Cell) : ℕ :=
  v.first.toNat+2*v.last.toNat+4*v.hole.toNat+8*v.token.toNat+16*v.src.toNat+32*v.present.toNat
def write (v : Cell) : Page :=
  (![digit v.n,digit v.x,digit v.z,digit v.u,digit v.y,digit v.a,digit v.b,
    digit (small (flags v)),digit (small 0)],false,false)
def read (p : Page) : Cell :=
  let d := fun i => small (p.1 i).val
  let bit := (p.1 7).val.testBit
  ⟨d 0,d 1,d 2,d 3,d 4,d 5,d 6,bit 0,bit 1,bit 2,bit 3,bit 4,bit 5⟩

abbrev Book := Page ≃ Row wide
theorem book_exists : Nonempty Book := by
  have h : Fintype.card Page = Fintype.card (Fin wide → Bool) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,← pow_mul,
      show wide=K*9+2 from rfl,pow_add]
    exact congrArg (fun t : ℕ => 2^(K*9)*t) (show 2*2=2^2 by decide)
  exact ⟨(Fintype.equivOfCardEq h).trans (Equiv.vectorEquivFin Bool wide).symm⟩

def enc (e : Book) : Seeded.Codec := fun v z =>
  e (write {a:=small (Frame.val v.reverse), b:=small (Frame.val z.reverse), src:=true})

structure Move where
  start : Bool := true
  head : Bool := true
  high : I := small 0
  rand : I := small 0
  cmp : I := small 0
  saved : Cell := {}
  carry : Cell := {}
  deriving Fintype

def move (s : Move) (v : Cell) : Move × Cell :=
  let a := if s.start then small (v.a.val/2+s.high.val) else v.a
  let b := if s.start then small (v.b.val/2+s.rand.val) else v.b
  let c := if s.start && s.cmp.val=0 then small (if a.val>b.val then 1 else if a.val<b.val then -1 else 0)
    else s.cmp
  let take := v.src && !s.saved.present
  let saved := if take then {n:=a,x:=b,u:=b,y:=a,last:=s.start,present:=true} else s.saved
  let r := if s.carry.present then s.carry else v
  ({s with head:=false, high:=small (v.a.val%2*(B/2)),rand:=small (v.b.val%2*(B/2)),cmp:=c,saved:=saved,carry:={v with src:=false,a:=small 0,b:=small 0}},
   {r with a:=a,b:=b,src:=v.src && !take,first:=s.head})

end
end BitRace.Replay.Composite.TwinTape

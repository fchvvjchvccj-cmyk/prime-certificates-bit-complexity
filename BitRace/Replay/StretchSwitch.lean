import BitRace.Replay.StretchMachine
import BitRace.Replay.StretchExit

/-! A bit-exact adapter between a sentinel-terminated column stack and
an unsentinelled row packet. A bounded amount of output may be delayed;
in particular the return pass can discard a final padding chunk without
assuming that zeros in the input or the marker delimit a column. -/
namespace BitRace.PowerClass.Stretch.Exchange
open Replay

structure Rule (Q : Type) (u m : ℕ) where
  tagged : Bool
  cell : Q → Column (u+1) → Q × Buffer m
  final : Q → Buffer m

inductive PC (Q : Type) (u m : ℕ) where
  | next (q : Q)
  | take (q : Q) (v : Buffer (u+1))
  | send (q : Q) (last : Bool) (v : Buffer m)
  | flip (q : Q)
  | copy (q : Q) (v : Bool)

noncomputable section
local instance (m : ℕ) : Fintype (Buffer m) := (List.finite_length_le Bool m).fintype
deriving instance Fintype for PC
end

variable {Q S : Type} {u m : ℕ}

def done (q : Q) (last : Bool) : PC Q u m := if last then .flip q else .next q

def put (q : Q) (last : Bool) (post : Bits) : PC Q u m :=
  if post=[] then done q last else .send q last (bound m post)

def got (F : Rule Q u m) (q : Q) (pre : Bits) : PC Q u m :=
  if h : pre.length=u+1 then
    let r := F.cell q ⟨pre,h⟩
    put r.1 false r.2.val
  else .take q (bound (u+1) pre)

def action (F : Rule Q u m) (ι : PC Q u m → S) (go : Q → S) : PC Q u m → Cmd S
  | .next q => .getA fun o =>
      ι (if o.isNone || (F.tagged && !(o.getD false)) then put q true (F.final q).val
        else got F q [o.getD false])
  | .take q v => .getA (fun o => ι (got F q (v.val++[o.getD false])))
  | .send q last t =>
      .putB (t.val.head?.getD false) (ι (put q last t.val.tail))
  | .flip q => .getB (fun o => match o with
      | none => go q
      | some v => ι (.copy q v))
  | .copy q v => .putA v (ι (.flip q))

def Linked (L : S → Cmd S) (F : Rule Q u m) (ι : PC Q u m → S) (go : Q → S) :=
  ∀ p, L (ι p) = action F ι go p

def sentinel (tagged : Bool) : Bits := if tagged then [false] else []

def input (tagged : Bool) (cs : List (Column (u+1))) : Bits :=
  cs.flatMap Subtype.val ++ sentinel tagged

def Good (tagged : Bool) (cs : List (Column (u+1))) : Prop :=
  ∀ c ∈ cs, tagged=true → c.val.head?=some true

def map (F : Rule Q u m) (q : Q) : List (Column (u+1)) → Q × Bits
  | [] => (q,(F.final q).val)
  | c::cs =>
    let v := F.cell q c
    let t := map F v.1 cs
    (t.1,v.2.val ++ t.2)

def bill (u j len : ℕ) := (u+1)*j + 3*len + 2

end BitRace.PowerClass.Stretch.Exchange

namespace BitRace.PowerClass.Stretch.Exchange
open Replay

variable {Q S : Type} {u m : ℕ} {F : Rule Q u m} {q : Q}
  {L : S → Cmd S} {ι : PC Q u m → S} {go : Q → S}
  {w a b : Bits} {tree : Tree}

theorem drain (h : Linked L F ι go) (bs : Bits)
    (r : Runs L (go q) w (bs.reverse ++ a) [] tree) :
    Runs L (ι (.flip q)) w a bs (timed (2*bs.length+1) tree) := by
  induction bs generalizing a with
  | nil =>
    rw [List.length_nil,mul_zero,timed_succ]
    exact .getB (by rw [h,action]) r
  | cons v bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,show 2*(bs.length+1)+1=(2*bs.length+1)+1+1 by omega,
      timed_succ,timed_succ]
    exact .getB (by rw [h,action]) (.putA (by change L (ι (.copy q v)) = _; rw [h,action]) (ih r))

theorem issue (h : Linked L F ι go) (last : Bool) (l : Bits) (len : l.length ≤ m)
    (r : Runs L (ι (done q last)) w a (l.reverse++b) tree) :
    Runs L (ι (put q last l)) w a b (timed l.length tree) := by
  induction l generalizing b with
  | nil => rw [put,ite_eq_left rfl];exact r
  | cons v l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [put,ite_eq_right (List.cons_ne_nil _ _),List.length_cons,timed_succ]
    rw [List.length_cons] at len
    have hit : (bound m (v::l)).val = v::l := value len
    exact .putB (by rw [h,action,hit]; rfl) (ih (by omega) r)

theorem fetch (h : Linked L F ι go) (pre rest : Bits)
    (len : (pre++rest).length = u+1)
    (r : Runs L (ι (put (F.cell q ⟨pre++rest,len⟩).1 false
      (F.cell q ⟨pre++rest,len⟩).2.val)) w a b tree) :
    Runs L (ι (got F q pre)) w (rest++a) b (timed rest.length tree) := by
  induction rest generalizing pre with
  | nil =>
    simp only [List.append_nil] at len r
    rw [got,dite_eq_left len]
    exact r
  | cons v rest ih =>
    have small : pre.length < u+1 := by
      rw [List.length_append,List.length_cons] at len
      omega
    have he : pre++v::rest=(pre++[v])++rest := by simp
    have rlen : ((pre++[v])++rest).length=u+1 := by rwa [← he]
    have eq : (⟨(pre++[v])++rest,rlen⟩ : Column (u+1)) = ⟨pre++v::rest,len⟩ :=
      Subtype.ext he.symm
    rw [got,dite_eq_right small.ne,List.length_cons,timed_succ]
    refine .getA (by rw [h,action,value small.le]) ?_
    exact ih (pre++[v]) rlen (by rw [eq];exact r)

end BitRace.PowerClass.Stretch.Exchange

namespace BitRace.PowerClass.Stretch.Exchange
open Replay

variable {Q S : Type} {u m : ℕ} {F : Rule Q u m} {q : Q}
  {L : S → Cmd S} {ι : PC Q u m → S} {go : Q → S}
  {w a b : Bits} {tree : Tree}

theorem end_of_input (h : Linked L F ι go)
    (r : Runs L (ι (put q true (F.final q).val)) w [] b tree) :
    Runs L (ι (.next q)) w (sentinel F.tagged) b (.tick tree) := by
  refine .getA (by rw [h,action]) ?_
  cases tag : F.tagged <;> exact r

theorem enter (h : Linked L F ι go) (v : Bool)
    (ok : F.tagged=true → v=true)
    (r : Runs L (ι (got F q [v])) w a b tree) :
    Runs L (ι (.next q)) w (v::a) b (.tick tree) := by
  refine .getA (by rw [h,action]) ?_
  cases tag : F.tagged with
  | false => exact r
  | true =>
    have := ok tag
    subst v
    exact r

theorem first (h : Linked L F ι go) (c : Column (u+1)) (ok : F.tagged=true → c.val.head?=some true)
    (r : Runs L (ι (.next (F.cell q c).1)) w a ((F.cell q c).2.val.reverse++b) tree) :
    Runs L (ι (.next q)) w (c.val++a) b (timed (u+1+(F.cell q c).2.val.length) tree) := by
  have advance := issue (q:=(F.cell q c).1) h false (F.cell q c).2.val (F.cell q c).2.property r
  obtain ⟨l,sz⟩ := c
  cases l with
  | nil => simp at sz
  | cons v vs =>
    have ck : F.tagged=true → v=true := fun t => Option.some.inj (ok t)
    have f := fetch (q:=q) h [v] vs sz advance
    have len : vs.length=u := Nat.succ.inj sz
    rw [timed_add,timed_succ]
    apply enter h v ck
    rw [len] at f
    exact f

theorem forward (h : Linked L F ι go) (cs : List (Column (u+1))) (ok : Good F.tagged cs)
    (r : Runs L (ι (.flip (map F q cs).1)) w [] ((map F q cs).2.reverse++b) tree) :
    Runs L (ι (.next q)) w (input F.tagged cs) b
      (timed ((u+1)*cs.length+(map F q cs).2.length+1) tree) := by
  induction cs generalizing q b with
  | nil =>
    rw [List.length_nil,mul_zero,zero_add,timed_succ]
    exact end_of_input h (issue (q:=q) h true (F.final q).val (F.final q).property r)
  | cons c cs ih =>
    have ok' : Good F.tagged cs := fun z hz => ok z (List.mem_cons_of_mem c hz)
    rw [map] at r ⊢
    simp only [List.reverse_append,List.append_assoc] at r
    have next := ih (q:=(F.cell q c).1) ok' r
    have now := first (q:=q) h c (ok c (by simp)) next
    rw [← timed_add] at now
    simp only [input,List.flatMap_cons,List.append_assoc,List.length_cons,
      List.length_append,Nat.mul_succ] at now ⊢
    convert now using 2
    omega

end BitRace.PowerClass.Stretch.Exchange

namespace BitRace.PowerClass.Stretch.Exchange
open Replay

variable {Q S : Type} {u m : ℕ} {F : Rule Q u m} {q : Q}
  {L : S → Cmd S} {ι : PC Q u m → S} {go : Q → S} {w : Bits} {tree : Tree}

theorem all (h : Linked L F ι go) (cs : List (Column (u+1))) (ok : Good F.tagged cs)
    (r : Runs L (go (map F q cs).1) w (map F q cs).2 [] tree) :
    Runs L (ι (.next q)) w (input F.tagged cs) []
      (timed (bill u cs.length (map F q cs).2.length) tree) := by
  have rev := drain (q:=(map F q cs).1) (a:=[]) h (map F q cs).2.reverse
    (by rw [List.reverse_reverse,List.append_nil];exact r)
  have pass := forward (q:=q) (b:=[]) h cs ok (by rw [List.append_nil];exact rev)
  rw [← timed_add,List.length_reverse] at pass
  rw [bill,show (u+1)*cs.length+3*(map F q cs).2.length+2 =
    ((u+1)*cs.length+(map F q cs).2.length+1)+(2*(map F q cs).2.length+1) by omega]
  exact pass

abbrev Positions (Q : Type) (u m : ℕ) (S : Type) := PC Q u m ⊕ S

def table (F : Rule Q u m) (go : Q → S) (L : S → Cmd S) :
    Positions Q u m S → Cmd (Positions Q u m S)
  | .inl p => action F Sum.inl (Sum.inr ∘ go) p
  | .inr s => embed Sum.inr (L s)

theorem run (F : Rule Q u m) (go : Q → S) (q : Q) (cs : List (Column (u+1)))
    (ok : Good F.tagged cs)
    (r : Runs L (go (map F q cs).1) w (map F q cs).2 [] tree) :
    Runs (table F go L) (.inl (.next q)) w (input F.tagged cs) []
      (timed (bill u cs.length (map F q cs).2.length) tree) :=
  all (F:=F) (q:=q) (go:=Sum.inr ∘ go) (ι:=Sum.inl) (fun _ => rfl) cs ok
    (relocate (L:=table F go L) Sum.inr (fun _ => rfl) r)

end BitRace.PowerClass.Stretch.Exchange

/-! A single extra high chunk creates room for a bounded affine target.
The decoder is one chunk behind: it drops the physical last chunk, not
the last nonzero symbol, so every blank original limb is preserved. -/
namespace BitRace.PowerClass.Stretch.Exchange
open Replay

variable {u v : ℕ}

def tag (c : Column u) : Column (u+1) := ⟨true::c.val,by simp [c.property]⟩

def untag (c : Column (u+1)) : Column u := ⟨c.val.tail,by rw [List.length_tail,c.property];omega⟩

theorem untag_tag (c : Column u) : untag (tag c) = c := rfl

theorem tagged (cs : List (Column u)) : input true (cs.map tag) = stack cs [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change _ = true :: (c.val ++ stack cs [])
    rw [← ih]
    simp only [input,tag,List.map_cons,List.flatMap_cons,List.cons_append,List.append_assoc]

theorem accepted (cs : List (Column u)) : Good true (cs.map tag) := by
  intro z hz _
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
  rfl

def data (c : Column v) : Buffer v := ⟨c.val,c.property.le⟩

structure Codec (u v : ℕ) where
  write : Bool → Column u → Column (v+1)
  read : Column (v+1) → Column u
  pad : Column (v+1)

namespace Codec

variable (D : Codec u v)

def pack (first : Bool) : List (Column u) → List (Column (v+1))
  | [] => [D.pad]
  | c::cs => D.write first c :: pack false cs

def raw (cs : List (Column u)) := input false (D.pack true cs)

theorem count (cs : List (Column u)) (first : Bool) : (D.pack first cs).length = cs.length+1 := by
  induction cs generalizing first with
  | nil => rfl
  | cons c cs ih => rw [pack,List.length_cons,ih,List.length_cons]

theorem raw_size (cs : List (Column u)) :
    (D.raw cs).length = (v+1)*(cs.length+1) := by
  have packet (rs : List (Column (v+1))) :
      (input false rs).length = (v+1)*rs.length := by
    induction rs with
    | nil => simp [input,sentinel]
    | cons c rs ih =>
      have eq : input false (c::rs) = c.val++input false rs := by simp [input]
      rw [eq,List.length_append,c.property,ih,List.length_cons,Nat.mul_succ,add_comm]
  rw [raw,packet,count]

def encode : Rule Bool u (v+1) where
  tagged := true
  cell first c := (false,data (D.write first (untag c)))
  final _ := data D.pad

def decode : Rule (Option (Column u)) v (u+1) where
  tagged := false
  cell prev w := (some (D.read w),match prev with
    | none => ⟨[],Nat.zero_le _⟩
    | some c => data (tag c))
  final _ := ⟨[false],by simp⟩

theorem encoded (cs : List (Column u)) (first : Bool) :
    (map D.encode first (cs.map tag)).2 = input false (D.pack first cs) := by
  induction cs generalizing first with
  | nil => simp [map,pack,input,encode,data,sentinel]
  | cons c cs ih =>
    rw [List.map_cons,map,pack]
    change (D.write first c).val ++ (map D.encode false (cs.map tag)).2 = _
    rw [ih]
    simp only [input,List.flatMap_cons,List.append_assoc]

def Correct (first : Bool) : List (Column u) → Prop
  | [] => True
  | c::cs => D.read (D.write first c) = c ∧ Correct false cs

def delayed (prev : Option (Column u)) := match prev with
  | none => []
  | some c => (tag c).val

theorem decoded (cs : List (Column u)) (prev : Option (Column u)) (first : Bool)
    (ok : D.Correct first cs) :
    (map D.decode prev (D.pack first cs)).2 = delayed prev ++ stack cs [] := by
  induction cs generalizing prev first with
  | nil => cases prev <;> rfl
  | cons c cs ih =>
    rw [Correct] at ok
    have step : (D.decode.cell prev (D.write first c)).1 = some c := congrArg some ok.1
    rw [pack,map]
    dsimp only
    rw [step]
    rw [ih _ _ ok.2]
    cases prev <;> simp [decode,delayed,data,tag,stack]

end Codec
end BitRace.PowerClass.Stretch.Exchange

namespace BitRace.PowerClass.Stretch.Exchange
open Replay

variable {u v : ℕ} {S : Type} {w : Bits} {t : Tree}

def pre (u v J : ℕ) := bill u J ((v+1)*(J+1))

def post (u v J : ℕ) := bill v (J+1) ((u+1)*J+1)

theorem full_length (cs : List (Column u)) : (stack cs []).length = (u+1)*cs.length+1 := by
  induction cs with
  | nil => simp [stack]
  | cons c cs ih =>
    rw [stack,List.length_cons,List.length_append,c.property,ih,List.length_cons,Nat.mul_succ]
    omega

namespace Codec
variable (D : Codec u v) (L : S → Cmd S) (s : S)

theorem outward (cs : List (Column u)) (r : Runs L s w (D.raw cs) [] t) :
    Runs (table D.encode (fun _ => s) L) (.inl (.next true)) w (stack cs []) []
      (timed (pre u v cs.length) t) := by
  have eq : (map D.encode true (cs.map tag)).2 = D.raw cs := D.encoded cs true
  have a := run (L:=L) (w:=w) (tree:=t) D.encode (fun _ => s) true (cs.map tag) (accepted cs)
    (by rw [eq];exact r)
  rwa [show D.encode.tagged=true by rfl,tagged,List.length_map,eq,raw_size] at a

theorem inward (cs : List (Column u)) (ok : D.Correct true cs)
    (r : Runs L s w (stack cs []) [] t) :
    Runs (table D.decode (fun _ => s) L) (.inl (.next none)) w (D.raw cs) []
      (timed (post u v cs.length) t) := by
  have eq : (map D.decode none (D.pack true cs)).2 = stack cs [] :=
    D.decoded cs none true ok
  have a := run (L:=L) (w:=w) (tree:=t) D.decode (fun _ => s) none (D.pack true cs)
    (fun _ _ h => (Bool.false_ne_true h).elim) (by rw [eq];exact r)
  rwa [count,eq,full_length] at a

end Codec
end BitRace.PowerClass.Stretch.Exchange

/-! One complete packet detour including both coded conversions and the
registered square-test clock. A positive square screen needs no return
trip. The bound below pays even the missing branch in full. -/
namespace BitRace.PowerClass.Stretch.Exchange

def roots (K J : ℕ) := (3*(J+1)+3)*(36*(K*(J+1))+2)

def detour (K J : ℕ) :=
  pre (5*K+1) (9*K-1) J + roots K J + post (5*K+1) (9*K-1) J

theorem polynomial {K : ℕ} (hk : 0 < K) (J : ℕ) :
    detour K J = 108*K*J^2+(380*K+14)*J+252*K+19 := by
  unfold detour pre post bill roots
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*K)]
  ring

theorem example_clock : detour 16384 9 = 203489425 := by decide +kernel

theorem bound_detour {K b J : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (fit : K*J ≤ b+K+1) : K * detour K J ≤ 200*b^2 := by
  have len : 7*(K*J) ≤ 8*b := by omega
  have l2 : 49*(K*J)^2 ≤ 64*b^2 := by
    simpa only [mul_pow,show (7:ℕ)^2=49 by decide,show (8:ℕ)^2=64 by decide] using
      Nat.pow_le_pow_left len 2
  have s2 : 64*K^2 ≤ b^2 := by
    simpa only [mul_pow,show (8:ℕ)^2=64 by decide] using Nat.pow_le_pow_left hb 2
  have cross : 56*(K*(K*J)) ≤ 8*b^2 := by
    calc
      _ = 8*K*(7*(K*J)) := by ring
      _ ≤ b*(8*b) := Nat.mul_le_mul hb len
      _ = _ := by ring
  have r : detour K J ≤ 108*K*J^2+381*K*J+253*K := by
    rw [polynomial (by omega),Nat.add_assoc _ (252*K) 19]
    exact Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ (by omega : 380*K+14 ≤ 381*K))) (by omega)
  calc
    _ ≤ K*(108*K*J^2+381*K*J+253*K) := Nat.mul_le_mul_left _ r
    _ = 108*(K*J)^2+381*(K*(K*J))+253*K^2 := by ring
    _ ≤ _ := by omega

theorem budget {K b J : ℕ} (hk : 16384 ≤ K) (hb : 8*K ≤ b)
    (width : J = (b+K+1)/K) :
    detour K J + b^2/400 ≤ 3*b^2/200 ∧
    6*nineteen K J + detour K J + b^2/400 ≤ 16*b^2/25 := by
  have fit : K*J ≤ b+K+1 := by rw [width];exact Nat.mul_div_le _ _
  have billable := (Nat.mul_le_mul_right _ hk).trans (bound_detour hk hb fit)
  have room := six_and_reserve hk hb
  rw [← width] at room
  omega

end BitRace.PowerClass.Stretch.Exchange

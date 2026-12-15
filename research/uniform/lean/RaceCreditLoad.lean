import RaceCreditMachine
import RaceStrideRead

/-! B 栈的记录省略已知的最高一位。读取次高位产生额外贡献，
    剩下的低位沿用带终止标记的编码。只处理内部已核验的记录。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace.Turn.History (frame)

inductive Phase
  | start | label | high (t : Bool) | extra | put (t : Bool)
  | mark (t : Bool) | digit (t : Bool)
  deriving Fintype, DecidableEq

abbrev State (d : ℕ) := Phase ⊕ PC d
variable {d k : ℕ} (e : State d ≃ Fin (k+1))

def ready (d : ℕ) : PC d := .inl ⟨1,by omega⟩
def scan (p : PC d) := e (.inr p)
def loc (p : Phase) := e (.inl p)

def program : Code k := fun i => match e.symm i with
  | .inr q => instr (scan e) q
  | .inl .start => (6,false,fun z => if z=some false then loc e .label else scan e (ready d))
  | .inl .label => (6,false,fun z => loc e (.high (z.getD false)))
  | .inl (.high t) => (6,false,fun z =>
      if t && z.getD false then loc e .extra else loc e (.put t))
  | .inl .extra => (3,false,fun _ => loc e (.put true))
  | .inl (.put t) => (3,t,fun _ => loc e (.mark t))
  | .inl (.mark t) => (6,false,fun z => if z=some false then loc e (.digit t) else loc e .start)
  | .inl (.digit t) => (6,false,fun _ => loc e (.put t))

theorem wire (p : PC d) : program e (scan e p)=instr (scan e) p := by
  unfold program
  rw [show e.symm (scan e p)=.inr p from e.symm_apply_apply _]

theorem capacity (d : ℕ) : Nonempty (State d ≃ Fin (d+14+1)) := by
  apply Nonempty.intro
  apply Fintype.equivFinOfCardEq
  have size : Fintype.card Phase=11 := by decide
  simp [State,PC,size]
  omega

def lower (a : Packet) := a.h.bits.take (a.bits-1)
def high (a : Packet) := decide (3*2^a.bits≤2*a.h)
def record (a : Packet) := false::a.twice::high a::frame (lower a)
def fee (a : Packet) := 3*a.bits+2+a.bonus.toNat

def source : List Packet → Bits
  | [] => []
  | a::L => source L ++ record a

theorem length (a : Packet) : (lower a).length=a.bits-1 := by
  rw [lower,List.length_take,Nat.size_eq_bits_len,Packet.bits]
  omega

theorem body (c : Bool) (x a b : Bits) (t : Bool) (l : Bits) (f : ℕ) :
    loop (program e) c (f+(3*l.length+1)) (loc e (.mark t)) x [] a (frame l++b) [] =
    loop (program e) c f (loc e .start) x [] (List.replicate l.length t++a) b [] := by
  induction l generalizing a with
  | nil =>
    change loop (program e) c (f+1) (loc e (.mark t)) x [] a (true::b) []=_
    rw [loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    rfl
  | cons u l ih =>
    rw [List.length_cons,show f+(3*(l.length+1)+1)=f+(3*l.length+1)+1+1+1 by omega]
    let z := f+(3*l.length+1)
    rw [loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    change loop (program e) c (z+1+1) (loc e (.digit t)) x [] a (u::(frame l++b)) [] = _
    rw [loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    change loop (program e) c (z+1) (loc e (.put t)) x [] a (frame l++b) [] = _
    rw [loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    change loop (program e) c z (loc e (.mark t)) x [] (t::a) (frame l++b) [] = _
    rw [show List.replicate (l.length+1) t=List.replicate l.length t++[t] by
      rw [List.replicate_add];rfl,List.append_assoc]
    exact ih (t::a)

end BitRace.OrbitEnd.Credit

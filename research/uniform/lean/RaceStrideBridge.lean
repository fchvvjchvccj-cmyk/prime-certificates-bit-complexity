import RaceStrideChain

/-! 将分块制证、按间距输出和独立验证接回统一协议。 -/
namespace BitRace.PlusTrace.Turn.History
open Turn.Order Solo

def produce (D n : ℕ) (z : Bits) : Option Bits :=
  if z.length=Step.width n then
    match Order.select n with
    | some c =>
      let a := Duo.read z+1
      let w := block D n
      if w ∣ c.j then
        if hn : 0<n then
          letI : NeZero n := ⟨hn.ne'⟩
          let l := c.j/w
          ((history n c w l a).bind fun A => A[l]?).map fun x => pack n.size x.val
        else none
      else (make n c w a).map (pack n.size)
    | none => if Step.judge n (Duo.read z+1) then some z else none
  else none

def verifyLog (D n : ℕ) (z : Bits) :=
  match Order.select n with
  | some c => if z.length=n.size then inspect n c.q c.j (block D n) (Duo.read z) else false
  | none => decide (z.length=Step.width n) && Step.judge n (Duo.read z+1)

theorem produce_eq (D n : ℕ) (z : Bits) : produce D n z=issue D n z := by
  rw [←sameWord]
  unfold produce issueLog
  split
  · cases Order.select n with
    | none => rfl
    | some c =>
      dsimp only
      split
      · unfold draw
        split
        · simp only [history_eq,Option.map_map,Function.comp_def]
        · rfl
      · rfl
  · rfl

theorem verify_eq (D n : ℕ) (z : Bits) : verifyLog D n z=Order.accept D n z := by
  unfold verifyLog Order.accept
  cases Order.select n with
  | none => rfl
  | some c => simp only [Order.verify,inspect_eq]

variable {n D : ℕ} {z y : Bits}

theorem sound (h : verifyLog D n y=true) :
    n.Prime ∧ 0<y.length ∧ y.length ≤ budget n.size :=
  Order.safe ((verify_eq D n y).symm.trans h)

theorem complete (hp : n.Prime) (d : ℕ) :
    ∃ z y : Bits, z.length=Step.width n ∧ produce d n z=some y ∧ verifyLog d n y=true := by
  simp only [produce_eq,verify_eq]
  exact Order.complete hp d

theorem rate {p : ℕ} [Fact p.Prime] (hb : 36≤p.size) (S : Finset Bits)
    (words : ∀ z ∈ S, z.length=Step.width p) (failed : ∀ z ∈ S, produce D p z=none) :
    scale p*S.card ≤ 2^Step.width p :=
  Order.loss (D:=D) hb S words (fun z hz => (produce_eq D p z).symm.trans (failed z hz))

theorem emitted {c : Job} (hz : z.length=Step.width n) (sel : Order.select n=some c)
    (dv : block D n ∣ c.j) (h : produce D n z=some y) (u : Bits) :
    let l := c.j / block D n
    let t := fetchTime n.size l
    ∃ B : List Bits, (history n c (block D n) l (Duo.read z+1)).map
      (List.map fun x => pack n.size x.val) = some B ∧ verifyLog D n y=true ∧ B.length ≤ l+1+(c.s-1)/block D n ∧
      loop readCode true t 0 u [] (tape B) (List.replicate l false) []=some (true,y) ∧
      loop readCode true (t-1) 0 u [] (tape B) (List.replicate l false) []=none := by
  have hv := (route sel).1
  have hn := hv.large
  have hn' : 0<n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hd : 0<block D n := by have := Nat.size_pos.mpr hn';unfold block;omega
  have ok : verifyLog D n y=true := by
    rw [verify_eq]
    exact Order.passes ((produce_eq _ _ _).symm.trans h)
  simp only [produce,ite_eq_left hz,sel,ite_eq_left dv,dite_eq_left hn',history_eq] at h
  obtain ⟨v,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨A,ha,he⟩ := Option.bind_eq_some_iff.mp ht
  let f := fun x : ZMod n => pack n.size x.val
  refine ⟨A.map f,by rw [history_eq,ha];rfl,ok,by rw [List.length_map];exact (count ha hd hv.pos).2,?_⟩
  apply fetch (b:=n.size)
  · intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact Order.size _ _
  · rw [List.getElem?_map,he];rfl

end BitRace.PlusTrace.Turn.History

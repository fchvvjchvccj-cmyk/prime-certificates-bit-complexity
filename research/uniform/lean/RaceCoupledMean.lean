import RaceCoupledSeed

/-! 在全部首次抽样上取平均。截止字仅在装载完成后读取。 -/
namespace BitRace.Replay.Composite.Clock.Seeded
open Columns ForceLoop
variable {Q : Type} (P : Core Q wide) (enc : Codec) (sel : Select)

def mean (F : List (Row wide) → ℚ) (v z : Bits) (xs : List (Row wide)) : Bits → ℚ
  | [] => F (enc v z::xs)
  | d::u =>
    let f := fun c => if v.length+1<16384 then mean F (d::v) (c::z) xs u
      else mean F [] [] (enc (d::v) (c::z)::xs) u
    if sel v.length then (f false+f true)/2 else f false

def score (b : ℕ) (xs : List (Row wide)) :=
  let p := observe P (288*cols b) P.initial xs
  5/3*expect (trip b) p-base b*potential p

theorem tailBound (b : ℕ) (xs : List (Row wide)) (h : xs.length=cols b) :
    net (base b) (draw (body P xs) 12 0) ≤ 25+score P b xs := by
  let m := 18*cols b
  let a := sweepTime wide (cols b)
  let p := observe P (288*cols b) P.initial xs
  have hp : 0 < m := by unfold m cols;omega
  have r : ready p (16*m-0) := by
    rw [show 16*m-0=288*cols b by unfold m;omega]
    exact observed ..
  have g := transfer (a:=a) (m:=m) (B:=base b) (by unfold base;positivity) hp (ratio _) p 0 r
  have e : mix (base b) a m 0 p = fun i => net (base b) (body P xs i) := by
    funext i
    simp only [body,h,mix,Nat.not_lt_zero,ite_false,Nat.sub_zero,min_eq_left (Nat.zero_le _),
      zero_mul,Nat.cast_zero,zero_add]
    rfl
  rw [e,zero_mul,Nat.cast_zero,zero_add] at g
  have eq : net (base b) (draw (body P xs) 12 0) =
      avg (fun i => net (base b) (body P xs i))+24 := by
    rw [random,avg];simp only [zero_add];norm_num
  change _ ≤ 25+(5/3*expect (a+2) p-base b*potential p)
  linarith

def charge (sel : Select) (i t : ℕ) := bill sel i t + count sel i t + 25

theorem bound (b : ℕ) (v z u : Bits) (xs : List (Row wide)) (hv : v.length<16384)
    (len : (v.length+u.length)/16384+1+xs.length=cols b) :
    net (base b) (feed P enc sel v z xs u) ≤
      charge sel v.length u.length + mean enc sel (score P b) v z xs u := by
  induction u generalizing v z xs with
  | nil =>
    have l : (enc v z::xs).length=cols b := by simp at len;rw [List.length_cons];omega
    rw [feed,net,delay,mean,charge,bill,List.length_nil,count]
    simp only [add_zero,Nat.div_eq_of_lt hv,zero_add,mul_one]
    push_cast
    linarith [tailBound P b (enc v z::xs) l]
  | cons d u ih =>
    let f := fun x => if v.length+1<16384 then feed P enc sel (d::v) (x::z) xs u
      else pad (wide+1) (feed P enc sel [] [] (enc (d::v) (x::z)::xs) u)
    let g := fun x => if v.length+1<16384 then mean enc sel (score P b) (d::v) (x::z) xs u
      else mean enc sel (score P b) [] [] (enc (d::v) (x::z)::xs) u
    have h (x : Bool) : net (base b) (f x)+1+(if sel v.length then 2 else 0) ≤
        charge sel v.length (d::u).length + g x := by
      rw [List.length_cons] at len
      unfold f g
      split
      · rename_i a
        have e : charge sel v.length (d::u).length =
            charge sel (d::v).length u.length + 1 + (if sel v.length then 2 else 0) := by
          rw [charge,bill,List.length_cons,count,ite_eq_left a,charge,bill,List.length_cons,
            show v.length+(u.length+1)=v.length+1+u.length by omega]
          split <;> omega
        rw [e]
        push_cast
        have l := ih (d::v) (x::z) xs a (by rw [List.length_cons];omega)
        split <;> linarith
      · rename_i a
        have e : charge sel v.length (d::u).length =
            charge sel 0 u.length + (wide+1) + 1 + (if sel v.length then 2 else 0) := by
          rw [charge,bill,List.length_cons,count,ite_eq_right a,charge,bill,
            show (v.length+(u.length+1))/16384+1=(0+u.length)/16384+1+1 by omega,mul_add,mul_one]
          split <;> omega
        rw [e,delay]
        push_cast
        have l := ih [] [] (enc (d::v) (x::z)::xs) (by simp)
          (by rw [List.length_cons,List.length_nil];omega)
        rw [List.length_nil] at l
        split <;> linarith
    rw [feed,mean]
    change net _ (Tree.tick (if sel v.length then Tree.fork (f false) (f true) else f false)) ≤
      _ + (if sel v.length then (g false+g true)/2 else g false)
    cases e : sel v.length
    · simpa [e,net] using h false
    · simp only [e,ite_true] at h
      simp only [ite_true,net]
      linarith [h false,h true]

def Cheap (n : ℕ) :=
  (extra n.size:ℚ)+2*count sel 1 n.size+
    mean enc sel (score P n.size) [true] [false] [] n.bits < 0

theorem pays {n : ℕ} (big : 2097152 ≤ n.size) (low : Cheap P enc sel n) :
    ((plan P enc sel).tree n).Pays n.size := by
  have h := bound P enc sel n.size [true] [false] n.bits [] (by decide)
    (by rw [Nat.size_eq_bits_len,List.length_singleton,List.length_nil,cols];omega)
  rw [List.length_singleton,Nat.size_eq_bits_len] at h
  have e : charge sel 1 n.size = extra n.size+2*count sel 1 n.size := by
    rw [charge,bill,show (1+n.size)/16384+1=cols n.size by unfold cols;omega,extra,setup]
    omega
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  have z : net (base n.size) ((plan P enc sel).tree n)<0 := h.trans_lt low
  rw [balance,sub_neg] at z
  have nn : 0≤((plan P enc sel).tree n).mass := by
    unfold Tree.mass
    exact Finset.sum_nonneg fun _ _ => (EF.weight_pos _).le
  exact z.trans_le (mul_le_mul_of_nonneg_right (bounds big).2.2.2.le nn)

theorem reduce [Fintype Q] {b₀ : ℕ} (big : 2097152 ≤ b₀)
    (valid : Valid (plan P enc sel).tree)
    (low : ∀ p : ℕ, p.Prime → b₀ ≤ p.size → Cheap P enc sel p) : D3.Frozen := by
  apply frozen_of_replay (plan P enc sel) valid (E:=b₀) (F:=b₀)
  · rintro b hb n rfl z _
    exact all P enc sel (big.trans hb) z
  · rintro b hb p hp rfl
    exact pays P enc sel (big.trans hb) (low p hp hb)
end BitRace.Replay.Composite.Clock.Seeded

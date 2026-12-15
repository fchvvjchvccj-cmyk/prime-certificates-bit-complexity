import LucasWatch

/-! 四个因子共用一个驻留帧。两条备用轨保存第三、第四因子，附一位最低列标记。
    每次乘法末次回扫直接把新结果和下个因子放在乘数轨，重新装入单热点。 -/
namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep MulDigit

def bits (K : ℕ) := 6*K+2
abbrev Spare (K : ℕ) := Digit K × Digit K × Bool
abbrev Col (K : ℕ) := Column (width K)
abbrev Wide (K : ℕ) := Column (bits K)
abbrev Full (K : ℕ) := Lane K ≃ Col K
abbrev Codec (K : ℕ) := (Col K × Spare K) ≃ Wide K

theorem codecs (K : ℕ) : Nonempty (Codec K) := by
  apply Fintype.card_eq.mp
  have sz (w : ℕ) : Fintype.card (Column w) = 2^w := by
    have he : Fintype.card (Column w) = Fintype.card (Fin w → Bool) :=
      Fintype.card_congr (Equiv.vectorEquivFin Bool w)
    rw [he,Fintype.card_fun]
    simp
  simp only [Col,Wide,Spare,Digit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,sz]
  rw [bits,width,show 6*K+2=4*K+1+(K+(K+1)) by omega]
  simp only [pow_add,pow_one]

variable {K : ℕ} (e : Full K) (d : Codec K)

def join (c : Col K) (s : Spare K) := d (c,s)

def changeCol (last : Bool) (c : Col K) (s : Spare K) :=
  if last then
    let (_,_,n,t,_) := e.symm c
    d (e (t,s.1,n,0,s.2.2),s.2.1,s.2.1,s.2.2)
  else join d c s

def rule (dir : Bool) : Rule (Mont.State K) (bits K) := fun q w =>
  if dir then
    let (c,s) := d.symm (revCol w)
    let v := Mont.reverse e q (revCol c)
    (v.1,revCol (changeCol e d q.mark (revCol v.2) s))
  else
    let (c,s) := d.symm w
    let v := Mont.forward e q c
    (v.1,join d v.2 s)

def rev (g : Col K → Spare K → Wide K) (c : Col K) (s : Spare K) := revCol (g (revCol c) s)

theorem flipped (g : Col K → Spare K → Wide K) (l : List (Col K)) (u : List (Spare K))
    (h : l.length=u.length) :
    Sweep.flip (List.zipWith g l u) =
    List.zipWith (rev g) (Sweep.flip l) u.reverse := by
  simp only [Sweep.flip,List.map_zipWith,List.reverse_zipWith h,←List.map_reverse,
    List.zipWith_map_left,rev,Mont.rev_rev]

theorem front (q : Mont.State K) (l : List (Col K)) (u : List (Spare K)) (h : l.length=u.length) :
    walk (rule e d false) q (List.zipWith (join d) l u) =
      let v := walk (Mont.forward e) q l
      (v.1,List.zipWith (join d) v.2 u) := by
  induction l generalizing q u with
  | nil => rfl
  | cons c l ih =>
    cases u with
    | nil => simp at h
    | cons s u =>
      have he : rule e d false q (join d c s) =
          ((Mont.forward e q c).1,join d (Mont.forward e q c).2 s) := by simp [rule,join]
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons,walk,he,ih _ _ h]

theorem back (q : Mont.State K) (l : List (Col K)) (u : List (Spare K)) (h : l.length=u.length) :
    walk (rule e d true) q (List.zipWith (rev (join d)) l u) =
      let v := walk (Mont.reverse e) q l
      (v.1,List.zipWith (rev (changeCol e d q.mark)) v.2 u) := by
  induction l generalizing q u with
  | nil => rfl
  | cons c l ih =>
    cases u with
    | nil => simp at h
    | cons s u =>
      have he : rule e d true q (rev (join d) c s) =
          ((Mont.reverse e q c).1,rev (changeCol e d q.mark) (Mont.reverse e q c).2 s) := by
        simp [rule,join,rev,Mont.rev_rev]
      have mark : (Mont.reverse e q c).1.mark=q.mark := rfl
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons,walk,he,ih _ _ h,mark]

end BitRace.OrbitEnd.Inline.Hardware

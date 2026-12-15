import BitRace.Replay.Composite.CountTracks

/-! 从真实九轨输入读取原数的非零位数和二幂因子的低零位数。 -/
namespace BitRace.Replay.Composite.CountGap

open Radix Radix.Pre Columns BitRace.Replay.Composite.Affine
noncomputable section

variable {N n f u k : ℕ}

def cell (n f u : ℕ) : Cell := book R (fun i => bit (save n (input f u) i))

theorem split (N n f u : ℕ) : GapCheck.data (N+1) n f u =
    cell n f u :: GapCheck.data N (n/2) (f/2) (u/2) := by
  have e : (fun i => save n (input f u) i / 2) = save (n/2) (input (f/2) (u/2)) := by
    funext i
    rcases i with _|i
    · simp [save]
    cases i <;> simp [save,input,frame]
  rw [GapCheck.data,rows,e]
  rfl

theorem as_digit (v : ℕ) : bit v = GapCheck.digit v := by
  simp [bit,GapCheck.digit]
  omega

theorem ones_step (n : ℕ) : ones n = val (GapCheck.digit n) + ones (n/2) := by
  by_cases h : n%2 = 1
  · have hh : ones (2*(n/2)+1) = ones (n/2)+1 := by simp [ones,Nat.bit1_bits]
    rw [show 2*(n/2)+1=n by omega] at hh
    simp [hh,val,GapCheck.digit,h,add_comm]
  · have hh := double (n/2)
    rw [show 2*(n/2)=n by omega] at hh
    simp [hh,val,GapCheck.digit,h]

theorem input_ok (hn : n < 2^N) (f u : ℕ) :
    erase (GapCheck.data N n f u) = GapCheck.data N n f u ∧
    dots (GapCheck.data N n f u) = ones n := by
  induction N generalizing n f u with
  | zero =>
    have : n = 0 := by rw [pow_zero] at hn; omega
    subst n
    exact ⟨rfl,rfl⟩
  | succ N ih =>
    rw [pow_succ] at hn
    obtain ⟨he,hd⟩ := ih (n := n/2) (by omega) (f/2) (u/2)
    rw [split]
    refine ⟨congrArg₂ List.cons (clean_of_empty _ ?_ ?_) he,?_⟩
    · simp [cell,read,save,input,frame,val,bit]
    · simp [cell,read,save,input,frame,val,bit]
    · rw [dots,hd,ones_step n]
      simp [read,cell,save,as_digit]

theorem lead_false (rs : Frame) : lead false rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [lead,prepare,val,ih]

theorem lead_ok (hk : k < N) (n u : ℕ) : lead true (GapCheck.data N n (2^k) u) = k := by
  induction k generalizing N n u with
  | zero =>
    cases N with
    | zero => omega
    | succ N => rw [split,lead]; simp [prepare,read,cell,save,input,frame,bit,val,lead_false]
  | succ k ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [split,lead,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hd : prepare true (cell n (2^k*2) u) = true := by
        simp [prepare,read,cell,save,input,frame,bit]
      rw [hd,ih (by omega)]
      simp [val,add_comm]

def check (a b : GapCheck.Mode) (n u : ℕ) :=
  GapCheck.valid a n u ∨ GapCheck.valid b n u

def yes (a b : GapCheck.Mode) := GapCheck.done a || GapCheck.done b

theorem init_check : check (.seek true) (.seek false) n u ↔ top n u := by
  constructor
  · rintro (⟨j,_,hl,he⟩ | ⟨j,_,hl,he⟩) <;> exact ⟨j,hl,he⟩
  · rintro ⟨j,hl,he⟩
    by_cases h : j%2 = 0
    · exact .inl ⟨j,by simp [h],hl,he⟩
    · exact .inr ⟨j,by simp [h],hl,he⟩

theorem probe_scan (a b : GapCheck.Mode) (hn : n < 2^N) (hu : u < 2^N) (f : ℕ) :
    let rs := GapCheck.data N n f u
    ∃ x y, walk run (.probe a b) rs = (.probe x y,rs) ∧ (yes x y = true ↔ check a b n u) := by
  induction N generalizing a b n f u with
  | zero =>
    rw [pow_zero] at hn hu
    refine ⟨a,b,rfl,?_⟩
    rw [show n = 0 by omega,show u = 0 by omega]
    simp [yes,check,GapCheck.done_spec]
  | succ N ih =>
    rw [pow_succ] at hn hu
    let g := fun s => GapCheck.advance s (GapCheck.digit n) (GapCheck.digit u)
    have hg : run (.probe a b) (cell n f u) = (.probe (g a) (g b),cell n f u) := by
      simp [run,cell,read,save,input,frame,as_digit,g]
    obtain ⟨x,y,he,hs⟩ := ih (n := n/2) (u := u/2) (g a) (g b) (by omega) (by omega) (f/2)
    refine ⟨x,y,?_,?_⟩
    · rw [split,walk]
      simp only [hg,he]
    · rw [hs,check,check,GapCheck.step a n u,GapCheck.step b n u]

end
end BitRace.Replay.Composite.CountGap

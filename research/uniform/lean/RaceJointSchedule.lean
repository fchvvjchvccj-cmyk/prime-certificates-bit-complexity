import RaceJointExamples

/-! 用有序事件表单独计算分叉时暂存的相邻迹。
    仅统计待执行分支的输入对，未计已输出的迹、当前工作区与地址。 -/
namespace BitRace.OrbitEnd.Joint
namespace Tree

inductive Event where
  | save | restore | output (k : ℕ)
  deriving Repr, DecidableEq

def trace (rightFirst : Bool) (k : ℕ) : Tree → List Event
  | .tip => [.output k]
  | .emit t => .output k :: trace rightFirst k t
  | .after t => trace rightFirst k t ++ [.output k]
  | .left t => trace rightFirst (2*k) t
  | .right t => trace rightFirst (2*k+1) t
  | .fork l r =>
    let a := trace rightFirst (2*k) l
    let b := trace rightFirst (2*k+1) r
    if rightFirst then .save :: (b ++ .restore :: a)
    else .save :: (a ++ .restore :: b)

def outputs : List Event → List ℕ
  | [] => []
  | .output k::t => k::outputs t
  | _::t => outputs t

theorem join (a b : List Event) : outputs (a++b)=outputs a++outputs b := by
  induction a with
  | nil => simp [outputs]
  | cons x a ih => cases x <;> simp [outputs,ih]

theorem preserves (rightFirst : Bool) (k : ℕ) (t : Tree) :
    (outputs (trace rightFirst k t)).Perm (keys k t) := by
  induction t generalizing k with
  | tip => exact List.Perm.refl _
  | emit t ih => exact (ih k).cons _
  | after t ih =>
    rw [trace,join,keys]
    exact (ih k).append_right _
  | left t ih => exact ih _
  | right t ih => exact ih _
  | fork l r il ir =>
    cases rightFirst <;> simp only [trace,keys,Bool.false_eq_true,ite_false,ite_true,outputs,join]
    · exact (il _).append (ir _)
    · exact ((ir _).append (il _)).trans List.perm_append_comm

def peak (d : ℕ) : List Event → ℕ
  | [] => d
  | .output _ :: t => peak d t
  | .save :: t => peak (d+1) t
  | .restore :: t => max d (peak (d-1) t)

def moves (b : ℕ) (e : List Event) := (e.count .save+e.count .restore)*(2*b)

theorem exampleSchedule : trace true 1 plan =
    [.save,.output 7,.restore,.save,.output 37,.restore,.output 259] ∧
    peak 0 (trace false 1 plan)=2 ∧ peak 0 (trace true 1 plan)=1 ∧
    outputs (trace false 1 plan)=[259,37,7] := by decide +kernel

theorem traffic (b : ℕ) : moves b (trace true 1 plan)=8*b ∧ moves b (trace false 1 plan)=8*b := by
  change 4*(2*b)=8*b ∧ 4*(2*b)=8*b
  omega

end Tree
end BitRace.OrbitEnd.Joint

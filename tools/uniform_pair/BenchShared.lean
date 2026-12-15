import Conjectures.PrimeCertificates.UniformPairResearch.SingleCounts

open UniformPair.Single

namespace SharedBench

-- 顺序版也先约化底数，且允许在首次回到一时退出。
def linear (base r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x =>
    let y := x * base % r
    if y = 1 then false else linear base r t y

def sequential (n r b : ℕ) := linear (n%r) r (b^2) 1

-- 找到首个需要完整扫描、与输入互素的候选。挑选样本的时间不计入对照。
def sample (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, r =>
    if r.gcd n = 1 && shared n r b then r else sample n b t (r+1)

def timed (f : ℕ → ℕ → ℕ → Bool) (n r b reps : ℕ) : IO ℕ := do
  let start ← IO.monoNanosNow
  let mut hits := 0
  for _ in [:reps] do
    if f n r b then hits := hits + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless hits = reps do throw <| IO.userError "基准样例未通过"
  return elapsed / reps

def compareAt (b : ℕ) : IO Unit := do
  let n := 2^b - 1
  let r := sample n b 4096 (b^2+1)
  unless 1 < r && sequential n r b && sharedMuls n r b == 2*b-1 do
    throw <| IO.userError "未找到满足条件的样本"
  let reps := max 4 (500000 / (b^2))
  -- 交换顺序，保留三个批次中的中位数。
  let mut times1 := #[]
  let mut times2 := #[]
  for i in [:3] do
    if i%2 = 0 then
      times1 := times1.push (← timed sequential n r b reps)
      times2 := times2.push (← timed shared n r b reps)
    else
      times2 := times2.push (← timed shared n r b reps)
      times1 := times1.push (← timed sequential n r b reps)
  IO.println s!"{b} {r} {reps} {b^2} {sharedMuls n r b} {(times1.qsort (· < ·))[1]!} {(times2.qsort (· < ·))[1]!}"

end SharedBench

-- 用同一个文件切换编译目录，直接对比修复前后的循环幂。计时包含系数逐位比较。
def main (args : List String) : IO Unit := do
  if args == ["row"] then
    IO.println "模数 单次同余检查纳秒"
    for r in [17,37,61,83,113] do
      let ns ← SharedBench.timed check 100003 r 3 1
      IO.println s!"{r} {ns}"
    return
  IO.println "位数 模数 每批次数 逐次模乘 共享模乘 逐次纳秒 共享纳秒"
  for b in [8,16,32,64,128,256,512] do SharedBench.compareAt b

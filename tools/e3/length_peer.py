"""从锁定的协作版抽出原声明，在已有 E3 依赖上重编所需的一位入口。"""
from pathlib import Path

root = Path("peer/BitRace")
out = Path("tools/e3")
coin = "BitRace.Replay.Composite.Ternary.Coin"


def part(name, start=1, end=None):
    path = root / f"{name}.lean"
    lines = path.read_text(encoding="utf8").splitlines()[start-1:end]
    return "\n".join(line for line in lines if not line.startswith("import ")) + "\n"


def export(name, *chunks):
    (out / f"Length{name}.lean").write_text("\n".join(chunks), encoding="utf8")



scout = part("Replay/ScoutBill", 1, 42).replace(
    "Ledger.Base M w (D.answer T)",
    "∀ p : ℕ, p.Prime → p.size < M → ∀ z : Bits, z.length=w p.size → D.answer T p z=true"
).replace(
    "Ledger.Honest w (D.answer T)",
    "∀ n : ℕ, ∀ z : Bits, z.length=w n.size → D.answer T n z=true → n.Prime"
)
export("Peer", "import tools.e3.LengthFrozen\nimport BitRace.Replay.FocusOriginal",
       scout, "end BitRace.Focus.Scout",
       part("Replay/BriefGuard"), "namespace BitRace.Brief",
       "open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep",
       part("Replay/BriefPrice", 18, 32), "end BitRace.Brief",
       part("CoinRace", 1, 10), part("CoinRace", 21, 61),
       f"end {coin}", f"namespace {coin}", "open Focus",
       "variable {w : Bits → ℕ} {ans : Bits → Bool}",
       part("Replay/CoinTail", 116).split("theorem ordinary_price")[0], f"end {coin}\n")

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
    (out / f"Power{name}.lean").write_text("\n".join(chunks), encoding="utf8")


export("Tri", "import tools.e3.BeyondRun",
       *(part("Replay/Tri"+name) for name in ["Start", "Number", "Run", "FastAll"]),
       part("TernaryRace", 86, 96), "end BitRace.Replay.Composite.Ternary\n")
export("Scout", "import tools.e3.BeyondRun\nimport BitRace.Replay.FrameDigest\nimport BitRace.Replay.FocusFrozen",
       part("Replay/Scout"), part("Replay/ScoutCore"), part("GuardedRace", 1, 63),
       "namespace BitRace.Focus.Sample", part("Replay/LogGrid", 34, 34),
       part("Replay/LogGrid", 52, 52), "end BitRace.Focus.Sample",
       part("Replay/BriefPrice", 1, 16), "end BitRace.Brief",
       part("BriefRace", 1, 25), "end BitRace.Brief\n")
export("Coin", "import tools.e3.PowerTri\nimport tools.e3.PowerScout",
       part("Replay/CoinTail", 1, 106), f"end {coin}",
       part("CoinRace", 1, 20), f"end {coin}",
       part("CoinRace", 67, 80), f"end {coin}\n")

#!/usr/bin/env python3
"""Display the first unequal pair at the longest matched prefix in the audit."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify_290 import as_be, back, require  # noqa: E402

AUDIT = json.loads((ROOT / "finite_290.json").read_bytes())
LAST = AUDIT["records"][-1]
STATE = ROOT / ("state_" + str(LAST["step"]) + ".bin")
VIEW = ROOT / "record.json"


def reconstruct():
    anchor = max((p for p in AUDIT["checkpoints"] if p["step"] < LAST["step"]),
                 key=lambda row: row["step"])
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "run"
        subprocess.run(["g++", "-std=c++20", "-O3", ROOT/"quaternary.cpp", "-o", exe], check=True)
        with tempfile.TemporaryFile(dir=tmp) as stream:
            inp = f"{AUDIT['seed']:x} {LAST['step']}\n"
            subprocess.run([exe], input=inp.encode(), stdout=stream, check=True)
            stream.seek(0)
            values = {}
            for t, line in enumerate(stream):
                if t == anchor["step"] or t == LAST["step"]:
                    step, width, match, saved = line.split()
                    require(t == int(step), "wrong step")
                    values[t] = int(saved, 16)
                    if t == LAST["step"]:
                        require(int(width) == LAST["digits"] and int(match) == LAST["matched_pairs"],
                                "native record")
    x = values[anchor["step"]]
    require(sha256(as_be(x)).hexdigest() == anchor["integer_be_sha256"], "anchor")
    print("Checkpoint matched at", anchor["step"], flush=True)
    for _ in range(anchor["step"], LAST["step"]):
        x += back(x)
    require(x == values[LAST["step"]], "record integer")
    print("Python and C++ agreed on the whole record state", LAST["step"])
    return x


def view(n):
    width = (n.bit_length()+1)//2
    k = LAST["matched_pairs"]
    require(width == LAST["digits"] and AUDIT["first_mismatch_histogram"][str(k)] == 1, "record")
    left = "".join(str(n >> (2*(width-i-1)) & 3) for i in range(k+1))
    right = "".join(str(n >> (2*i) & 3) for i in range(k+1))
    require(left[:-1] == right[:-1] and left[-1] != right[-1], "not the claimed first mismatch")
    return dict(LAST, from_high_end=left, from_low_end=right, integer_be_sha256=sha256(as_be(n)).hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--replay", action="store_true", help="recompute with C++ and independent Python suffix")
    p.add_argument("--write", action="store_true", help="recompute and save the record")
    args = p.parse_args()
    n = reconstruct() if args.write or args.replay else int.from_bytes(STATE.read_bytes(), "big")
    v = view(n)
    raw = (json.dumps(v, indent=2, sort_keys=True)+"\n").encode()
    if args.write:
        STATE.write_bytes(as_be(n))
        VIEW.write_bytes(raw)
    require(as_be(n) == STATE.read_bytes() and VIEW.read_bytes() == raw, "damaged record")
    print("Step", v["step"], "digits", v["digits"])
    print("From high end", v["from_high_end"])
    print("From low end ", v["from_low_end"])


if __name__ == "__main__":
    main()

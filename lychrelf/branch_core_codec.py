"""Complete finite-state literal codecs for selected returning-core languages.

Unlike a free-word codec, a branch choice is available only at its current
state. The machine-readable path certificates and the all-width argument
are documented in docs/branch-core-codecs.md.
"""

from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True)
class BranchCoreCode:
    """An initial choice, a finite legal branch path, and a terminal choice."""

    initial: int
    steps: tuple[int, ...]
    terminal: int


class BranchCoreCodec:
    """Bijection between accepted finite-state codes and all returning cores."""

    def __init__(self, base, certificate=None):
        if certificate is None:
            path = Path(__file__).resolve().parents[1] / "results/branch_core_codecs.json"
            certificate = json.loads(path.read_text(encoding="utf-8"))
        rows = {row["base"]: row for row in certificate["rows"]}
        if base not in rows:
            raise ValueError("no complete branch-code certificate for this base")
        self.base = base
        self.record = rows[base]
        self.nodes = self.record["nodes"]

    @staticmethod
    def _choice(choices, index):
        if type(index) is not int or not 0 <= index < len(choices):
            raise ValueError("invalid state-dependent code choice")
        return choices[index]

    def encode(self, code):
        if not isinstance(code, BranchCoreCode) or not isinstance(code.steps, tuple):
            raise ValueError("a BranchCoreCode is required")
        start = self._choice(self.record["initials"], code.initial)
        state, left_parts, right_parts = start["node"], [], []
        for choice in code.steps:
            path = self._choice(self.nodes[state]["paths"], choice)
            left_parts.append(path["left"])
            right_parts.append(path["right"])
            state = path["target"]
        terminal = self._choice(self.nodes[state]["terminals"], code.terminal)
        return tuple(d for part in left_parts + [terminal["word"]] + right_parts[::-1]
                     for d in part) + (start["low_digit"],)

    def decode(self, digits):
        """Parse literal contexts by finite-state dynamic programming.

        Original arithmetic carries imply uniqueness for complete cores;
        the parser also checks that its successful derivation is unique.
        No recursion limit or search-depth cutoff is used.
        """
        try:
            word = tuple(digits)
        except TypeError as error:
            raise ValueError("a nonempty base-digit sequence is required") from error
        if not word or any(type(d) is not int or not 0 <= d < self.base for d in word):
            raise ValueError("a nonempty base-digit sequence is required")
        inner_length, parsed = len(word)-1, {}
        for depth in range(inner_length//2, -1, -1):
            end = inner_length-depth
            for state, node in enumerate(self.nodes):
                matches = []
                for index, stop in enumerate(node["terminals"]):
                    if len(stop["word"]) == end-depth and tuple(stop["word"]) == word[depth:end]:
                        matches.append(("stop", index))
                for index, path in enumerate(node["paths"]):
                    length = len(path["left"])
                    if (2*length <= end-depth and (path["target"], depth+length) in parsed
                            and tuple(path["left"]) == word[depth:depth+length]
                            and tuple(path["right"]) == word[end-length:end]):
                        matches.append(("path", index))
                if len(matches) > 1:
                    raise ValueError("ambiguous literal derivation in the certificate")
                if matches:
                    parsed[state, depth] = matches[0]
        starts = [(index, start) for index, start in enumerate(self.record["initials"])
                  if start["low_digit"] == word[-1] and (start["node"], 0) in parsed]
        if len(starts) != 1:
            raise ValueError("word has no unique returning-core code")
        initial, start = starts[0]
        state, depth, steps = start["node"], 0, []
        while True:
            kind, index = parsed[state, depth]
            if kind == "stop":
                return BranchCoreCode(initial, tuple(steps), index)
            steps.append(index)
            path = self.nodes[state]["paths"][index]
            state, depth = path["target"], depth+len(path["left"])

    def counts(self, maximum_width):
        """Exact coefficients from the complete finite-state grammar."""
        if type(maximum_width) is not int or maximum_width < 0:
            raise ValueError("maximum_width must be a nonnegative integer")
        inner = [[0]*maximum_width for _ in self.nodes]
        result = [0]*(maximum_width+1)
        for size in range(maximum_width):
            for state, node in enumerate(self.nodes):
                count = sum(len(stop["word"]) == size for stop in node["terminals"])
                for path in node["paths"]:
                    remainder = size-2*len(path["left"])
                    if remainder >= 0:
                        count += inner[path["target"]][remainder]
                inner[state][size] = count
            result[size+1] = sum(inner[start["node"]][size] for start in self.record["initials"])
        return result

"""Build a C++ experiment in a temporary folder, or use an explicit build."""
from contextlib import contextmanager
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


@contextmanager
def executable(stem, *, bin_dir=None, gmp=False, openmp=False):
    if Path(stem).name != stem or not stem.isidentifier():
        raise ValueError("a source stem is required")
    if bin_dir is not None:
        binary = (Path(bin_dir)/stem).resolve()
        if not binary.is_file():
            raise FileNotFoundError(binary)
        yield binary
        return
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/stem
        cmd = ["g++", "-std=c++20", "-O3", "-Wall", "-Wextra",
               ROOT/"scripts"/(stem+".cpp"), "-o", binary]
        if gmp:
            cmd.extend(["-lgmpxx", "-lgmp"])
        if openmp:
            cmd.append("-fopenmp")
        subprocess.run(cmd, check=True)
        yield binary


def one_run_graphs(base, patterns, digits, *, bin_dir=None):
    """Schedule one-run cases and decode the useful labelled subgraphs."""
    words = ["".join(map(str, pattern)) for pattern in patterns]
    digits = tuple(digits)
    queries = "".join(f"{base} {word} {len(digits)} " + " ".join(map(str, digits)) + "\n"
                      for word in words)
    with executable("one_run_graph", bin_dir=bin_dir) as exe:
        lines = iter(subprocess.check_output([exe], text=True, input=queries).splitlines())
    for word in words:
        kind, b, pattern, n, total = next(lines).split()
        if (kind, b, pattern) != ("G", str(base), word):
            raise ValueError("graph header")
        graph, ends = {}, {}
        for line in lines:
            tag, *row = line.split()
            u, v, *label = map(int, row)
            if tag == "Z":
                if label or u != len(graph) or v != sum(map(len, graph.values())):
                    raise ValueError("incomplete useful graph")
                counts = dict(vertices=int(n), edges=int(total), useful_vertices=u, useful_edges=v)
                yield word, counts, dict(sorted(graph.items())), ends
                break
            if not 0 <= u < int(n):
                raise ValueError("vertex index")
            graph.setdefault(u, [])
            if tag == "T" and not label and v in digits and u not in ends:
                ends[u] = v
            elif (tag == "A" and 0 <= v < int(n) and len(label) == 2*len(word)
                  and all(0 <= d < base for d in label)):
                graph[u].append((v, tuple(label[:len(word)]), tuple(label[len(word):])))
                graph.setdefault(v, [])
            else:
                raise ValueError("graph row")
        else:
            raise ValueError("missing useful graph")
    if next(lines, None) is not None:
        raise ValueError("unexpected output")

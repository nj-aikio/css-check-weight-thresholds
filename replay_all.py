"""Check the delivered Lean declarations, the bundled finite checks, and seven public code matrices.

Requires Lean 4.28.0 (Lake) and Python 3 with NumPy. Run python replay_all.py
or supply --lake /path/to/lake. The accompanying manuscript states the scope
of the included proofs. A successful check applies to those declarations.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE / "lean_proof"
DATA = HERE / "replay_data"
SEARCH = HERE / "witness_search"


def run(argv, cwd, env):
    print("+", subprocess.list2cmdline([str(arg) for arg in argv]), flush=True)
    completed = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    print(completed.stdout, end="", flush=True)
    completed.check_returncode()
    return completed.stdout


def has_placeholder(source):
    syntax = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"|\b(?:sorry|admit|sorryAx|native_decide|axiom)\b')
    comment = re.compile(r'/-|-/')
    # Inside nested block comments, quotes and line-comment markers are ordinary text.
    depth = 0
    index = 0
    while index < len(source):
        if depth:
            delim = comment.search(source, index)
            if delim is None:
                return False  # Lean reports an unterminated block comment.
            depth += 1 if delim.group() == '/-' else -1
            index = delim.end()
        else:
            m = syntax.search(source, index)
            if m is None:
                return False
            token = m.group()
            if token == '/-':
                depth = 1
            elif token[0] not in '"-':
                return True
            index = m.end()
    return False


def lean_checks(lake):
    executable = shutil.which(lake)
    if not executable and lake == "lake":
        workspace_bin = HERE.parent / "work" / "toolchain" / "lean-4.28.0-windows" / "bin"
        if (workspace_bin / "lake.exe").is_file():
            executable = str(workspace_bin / "lake.exe")
    if not executable:
        raise ValueError("Lake executable missing. Install the pinned toolchain or pass --lake.")
    executable = str(Path(executable).resolve())
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    env["PATH"] = str(Path(executable).parent) + os.pathsep + env.get("PATH", "")
    version = run([executable, "env", "lean", "--version"], PROJECT, env)
    if not re.search(r"\bversion 4\.28\.0(?:\s|,|\))", version):
        raise ValueError("This audit requires Lean 4.28.0.")
    sources = [PROJECT / "LeanProof.lean", *(PROJECT / "LeanProof").rglob("*.lean")]
    # Scan the shipped mathematical sources as a second check, including example commands
    # whose local bodies might not be exported as named theorems.
    for source in sources:
        if has_placeholder(source.read_text(encoding="utf-8")):
            raise ValueError(f"Proof placeholder or axiom token in {source.name}.")
    run([executable, "build"], PROJECT, env)
    report = run([executable, "env", "lean", "-DwarningAsError=true", "Audit.lean"], PROJECT, env)
    discovered = {".".join(p.relative_to(PROJECT).with_suffix("").parts)
                  for p in (PROJECT / "LeanProof").rglob("*.lean")}
    discovered.add("LeanProof")
    loaded = set(re.findall(r"^REPLAY_MODULE (\S+)\s*$", report, re.MULTILINE))
    if loaded != discovered:
        raise ValueError(f"Library root coverage mismatch. Missing {discovered-loaded}, extra {loaded-discovered}.")
    if not re.search(r"Fresh Lean kernel checked [1-9][0-9]* transitive declarations\.", report):
        raise ValueError("The fresh kernel replay did not report completion.")


def z_distance(rows, logical_count, n):
    # Minimum weight per joint (logical, stabilizer) syndrome, over all supports.
    costs = {0: 0}
    for j in range(n):
        col = sum(((row >> j) & 1) << i for i, row in enumerate(rows))
        previous = costs.copy()
        for syndrome, weight in previous.items():
            new = syndrome ^ col
            costs[new] = min(costs.get(new, n + 1), weight + 1)
    return min(w for syndrome, w in costs.items() if 0 < syndrome < 1 << logical_count)


def check_published_distances():
    records = json.loads((SEARCH / "wjs_frontier.json").read_bytes())["protocols"]
    for p in records:
        if p["d_Z"] < 4:
            continue
        rows = [int(s, 2) for s in p["generator_matrix_rows"]]
        d = z_distance(rows, p["k"], p["n"])
        if d != p["d_Z"]:
            raise ValueError(f"Incorrect distance at Wills–Jain–Singh index {p['index']}.")
        print(f"Published index {p['index']}: n={p['n']}, k={p['k']}, independently verified d_Z={d}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable for the pinned toolchain")
    args = parser.parse_args()
    lean_checks(args.lake)
    python_env = os.environ.copy()
    python_env.pop("PYTHONOPTIMIZE", None)
    for script in ("screen_wjs.py", "test_sparse_spaces.py"):
        run([sys.executable, "-B", "-X", "utf8", SEARCH / script], HERE, python_env)
    check_published_distances()
    run([sys.executable, "-B", "-X", "utf8", DATA / "finite_replay.py"], HERE, python_env)
    print("PASS: delivered Lean declarations and finite calculations.")


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))

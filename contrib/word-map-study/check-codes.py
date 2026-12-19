import concurrent.futures as cf
import os
import subprocess as sp
from pathlib import Path as P


def check(f):
    p = sp.run(
        ["lean", "-R", "lean-cases", "-o", f.with_suffix(".olean"), f],
        text=True,
        capture_output=True,
        env={**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_PATH": ".:lean-cases"},
        timeout=180,
    )
    f.with_suffix(".log").write_text(p.stdout + p.stderr)
    return f.name, p.returncode, p.stdout[-105:]


with cf.ThreadPoolExecutor(18) as pool:
    files = sorted(P("lean-cases").glob("Book*.lean"))
    assert len(files) == 19
    r = list(pool.map(check, files))
    for row in r:
        print(*row)
    assert all(result == 0 and "sorryAx" not in end for _, result, end in r)

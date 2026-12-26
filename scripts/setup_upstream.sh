#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
UPSTREAM="$ROOT/upstream"
PINS="$ROOT/benchmarks/upstream_pins.json"
UPDATE=0

if [[ "${1:-}" == "--update" ]]; then
  UPDATE=1
elif [[ $# -gt 0 ]]; then
  echo "Usage: $0 [--update]" >&2
  exit 2
fi

mkdir -p "$UPSTREAM" "$ROOT/benchmarks"

if [[ "$UPDATE" -eq 1 ]]; then
  echo "[update] Fetching latest upstream HEADs and updating $PINS..."
  python3 - <<'PY' "$UPSTREAM" "$PINS"
import json, pathlib, subprocess, sys

upstream = pathlib.Path(sys.argv[1])
pins_path = pathlib.Path(sys.argv[2])
pins = json.loads(pins_path.read_text())

for name, meta in pins.items():
    url = meta["url"]
    dest = upstream / name
    if not (dest / ".git").exists():
        print(f"[clone] {name} <- {url}")
        subprocess.check_call(["git", "clone", "--depth", "1", url, str(dest)])
    else:
        print(f"[fetch] {name}")
        subprocess.check_call(["git", "-C", str(dest), "fetch", "--depth", "1", "origin", "HEAD"])
        subprocess.check_call(["git", "-C", str(dest), "checkout", "--detach", "FETCH_HEAD"])

    sha = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
    subject = subprocess.check_output(["git", "-C", str(dest), "log", "-1", "--format=%s"], text=True).strip()
    date = subprocess.check_output(["git", "-C", str(dest), "log", "-1", "--format=%cI"], text=True).strip()
    pins[name] = {"url": url, "sha": sha, "date": date, "subject": subject}

pins_path.write_text(json.dumps(pins, indent=2) + "\n")
print(f"[ok] updated {pins_path} with {len(pins)} repos")
for k, v in pins.items():
    print(f"  {k}: {v['sha'][:12]} ({v['date'][:10]}) {v['subject'][:60]}")
PY
  exit 0
fi

python3 - <<'PY' "$UPSTREAM" "$PINS"
import json, pathlib, subprocess, sys

upstream = pathlib.Path(sys.argv[1])
pins_path = pathlib.Path(sys.argv[2])
pins = json.loads(pins_path.read_text())

for name, meta in pins.items():
    url = meta["url"]
    sha = meta["sha"]
    dest = upstream / name

    if (dest / ".git").exists():
        cur = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
        if cur == sha:
            print(f"[ok] {name} already at pinned {sha[:12]}")
            continue
    else:
        dest.mkdir(parents=True, exist_ok=True)
        subprocess.check_call(["git", "-C", str(dest), "init", "-q"])
        subprocess.check_call(["git", "-C", str(dest), "remote", "add", "origin", url])

    print(f"[pin] {name} -> {sha[:12]}")
    res = subprocess.run(
        ["git", "-C", str(dest), "fetch", "--depth", "1", "origin", sha],
        check=False,
    )
    if res.returncode != 0:
        # Fallback for remotes that disallow fetching arbitrary SHAs at depth 1.
        subprocess.check_call(["git", "-C", str(dest), "fetch", "origin"])
        subprocess.check_call(["git", "-C", str(dest), "checkout", "--detach", sha])
    else:
        subprocess.check_call(["git", "-C", str(dest), "checkout", "--detach", "FETCH_HEAD"])

    cur = subprocess.check_output(["git", "-C", str(dest), "rev-parse", "HEAD"], text=True).strip()
    if cur != sha:
        raise SystemExit(f"ERROR: {name} ended up at {cur}, expected {sha}")
    print(f"[ok] {name} pinned at {sha[:12]}")
PY

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export SOURCE_DATE_EPOCH=1797638400
export PYTHONDONTWRITEBYTECODE=1
lean --version
lake build
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex
if grep -E 'Overfull|Underfull|Warning|Missing character' main.log; then
    echo "TeX diagnostics require review" >&2
    exit 1
fi
rm main.log
qpdf --check main.pdf
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
test "$pages" = 13
python3 - <<'PY'
import getpass, re, subprocess
from pathlib import Path
raw = Path('main.tex').read_bytes() + b'\n' + b'\n'.join(
    subprocess.check_output(cmd) for cmd in (
    ['pdftotext','main.pdf','-'],['pdfinfo','main.pdf'],
    ['qpdf','--qdf','--object-streams=disable','main.pdf','-']))
pattern = rb'/home/|/mnt/|/Users/|[a-z]:\\[a-z]+\\|\bD-0[0-9]{3}\b|d0[0-9]{3}-|_[0-9]{4}\b'
user = getpass.getuser().encode()
if re.search(pattern, raw, re.I) or (len(user) >= 5 and user in raw):
    raise SystemExit("Review manuscript identifiers")
print("PDF verified, 13 pages, local identifier scan clear")
PY
sha256sum --check SHA256SUMS.txt
diff -u <(cut -c67- SHA256SUMS.txt | LC_ALL=C sort) \
        <(find . -path ./.lake -prune -o -type f ! -name SHA256SUMS.txt -printf '%P\n' | LC_ALL=C sort)

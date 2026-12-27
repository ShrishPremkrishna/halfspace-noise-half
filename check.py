"""Check the source index. No Lean compiler or kernel is invoked here."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
index = (root / 'claims.md').read_text()
count = 0
for row in index.splitlines():
    if not row.startswith('| ') or '.lean)' not in row:
        continue
    _, claim, names, location, _ = row.split('|')
    path = re.search(r'\((lean/[^)]+[.]lean)\)', location).group(1)
    text = (root / path).read_text()
    for name in re.findall(r'\x60(\w+)\x60', names):
        if not re.search(r'^(?:theorem|lemma|def|abbrev) ' + re.escape(name) + r'\b', text, re.M):
            raise SystemExit(f'Missing {name} in {path}')
        count += 1
if count < 25:
    raise SystemExit('Incomplete declaration index')
for path in (root / 'lean').glob('**/*.lean'):
    if any(part.startswith('.') for part in path.relative_to(root).parts):
        continue
    if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', path.read_text()):
        raise SystemExit(f'Unexpected proof shortcut in {path}')
print(f'Found {count} indexed declarations.')

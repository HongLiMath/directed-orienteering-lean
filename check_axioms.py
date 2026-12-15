"""Check the reports printed by Lean when elaborating Audit.lean."""
import re
import sys
from pathlib import Path

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REQUIRED = {'DirectedOP.' + name for name in (
    'directed_none', 'directed_returns', 'directed_spec',
    'directed_orienteering', 'directed_ratio'
)}


def check(path):
    report = path.read_text(encoding='utf-8-sig')
    if 'sorryAx' in report or 'error:' in report:
        raise SystemExit('Lean reported a placeholder or an elaboration error.')
    found = set()
    for name, items in re.findall(
        r"'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]", report
    ):
        unexpected = set(s.strip() for s in items.split(',') if s.strip()) - ALLOWED
        if unexpected:
            raise SystemExit(f'Unexpected axiom in {name}: {sorted(unexpected)}')
        found.add(name)
    missing = REQUIRED - found
    if missing:
        raise SystemExit(f'Missing axiom reports: {sorted(missing)}')
    print(f'Checked {len(found)} axiom reports, including both approximation bounds.')


if __name__ == '__main__':
    check(Path(sys.argv[1]))

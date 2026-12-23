#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lake build ExtensiveAmenability.Challenge ExtensiveAmenability.Solution
lake env lean -DwarningAsError=true ExtensiveAmenability/Solution.lean
# Match Palomar's direct compilation: no Lake -D options, and publish the
# result under a different module name. Deliberate placeholders are expected.
mkdir -p "$work/PalomarCanonicalCheck"
lake env lean -o "$work/PalomarCanonicalCheck/Challenge.olean" ExtensiveAmenability/Challenge.lean
python3 - "$work" <<'PY'
import json, pathlib, re, sys
root = pathlib.Path('.')
config = json.loads((root / 'ExtensiveAmenability/comparator.json').read_text())
assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
assert config['challenge_module'] == 'ExtensiveAmenability.Challenge'
assert config['solution_module'] == 'ExtensiveAmenability.Solution'
assert len(config['theorem_names']) == 13
assert config['definition_names'] == []
challenge = (root / 'ExtensiveAmenability/Challenge.lean').read_text()
solution = (root / 'ExtensiveAmenability/Solution.lean').read_text()
assert len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000
assert all((re.fullmatch(r'(?:public )?import Mathlib(?:\.[A-Za-z0-9_.]+)?', line)) for line in challenge.splitlines() if re.match(r'(?:public )?import ', line))
for file in root.joinpath('ExtensiveAmenability').rglob('*.lean'):
    src = file.read_text()
    assert len(src.splitlines()) <= 10000, file
    if file.name != 'Challenge.lean':
        assert not re.search(r'\bimport\s+(?:ExtensiveAmenability\.)?Challenge\b', src), file
        assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', src), file
assert len(re.findall(r'\bsorry\b', challenge)) == 13
declarations = re.findall(r'^theorem (\w+)\b(.*?)(?=^theorem |\Z)', challenge, re.M | re.S)
assert {name for name, body in declarations if 'by sorry' in body} == {
    n.rsplit('.', 1)[1] for n in config['theorem_names']}
assert len(re.findall(r'\bsorry\b', '\n'.join(
    line for line in challenge.splitlines() if line.strip() == 'by sorry'))) == len(config['theorem_names'])
assert len(config['theorem_names']) == len(set(config['theorem_names']))
# Audit every exported proof even if some declarations are still absent.
work = pathlib.Path(sys.argv[1])
missing = []
for name in config['theorem_names']:
    short = name.rsplit('.', 1)[1]
    pattern = rf'theorem {re.escape(short)}\b(.*?) :=\n'
    left = re.search(pattern, challenge, re.S)
    right = re.search(pattern, solution, re.S)
    if not right:
        missing.append(name)
        continue
    assert left and left.group(1) == right.group(1), name
(work / 'missing').write_text(''.join(name + '\n' for name in missing))
config['theorem_names'] = [n for n in config['theorem_names'] if n not in missing]
(work / 'audit.json').write_text(json.dumps(config))
path = pathlib.Path(sys.argv[1]) / 'Audit.lean'
path.write_text('import ExtensiveAmenability.Solution\n' + ''.join('#print axioms ' + n + '\n' for n in config['theorem_names']))
PY
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true \
  --run Palomar/CheckStatements.lean PalomarCanonicalCheck.Challenge "$work/audit.json" ExtensiveAmenability.Solution

lake env lean "$work/Audit.lean" > "$work/axioms.txt"
cat "$work/axioms.txt"
python3 - "$work/axioms.txt" <<'PY'
import json, pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
config = json.loads(pathlib.Path(sys.argv[1]).with_name('audit.json').read_text())
for name in config['theorem_names']:
    match = re.search(re.escape("'" + name + "' depends on axioms:") + r'\s*\[([^]]*)\]', text)
    assert match, f'Missing axiom audit for {name}'
    axioms = {a.strip() for a in match.group(1).split(',') if a.strip()}
    assert axioms <= set(config['permitted_axioms']), (name, axioms)
PY
if [[ -s "$work/missing" ]]; then
  echo "Missing required Solution declarations:" >&2
  cat "$work/missing" >&2
  exit 1
fi
echo 'Local Palomar checks passed. Hosted verification remains separate.'

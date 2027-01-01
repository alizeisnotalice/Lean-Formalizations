#!/usr/bin/env python3
"""Check this source-only distribution, not the mathematical proofs."""
from pathlib import Path
import csv
import hashlib
import json
import re
import tomllib

root = Path(__file__).resolve().parents[1]

def verify_manifest(base, filename):
    listed = set()
    for line in (base / filename).read_text().splitlines():
        sha, rel = line.split('  ', 1)
        assert rel not in listed, rel
        p = base / rel
        assert p.is_file() and p.resolve().is_relative_to(base.resolve()), rel
        assert hashlib.sha256(p.read_bytes()).hexdigest() == sha, rel
        listed.add(rel)
    assert listed == {str(p.relative_to(base)) for p in base.rglob('*')
                      if p.is_file() and p != base / filename}, base.name
    return len(listed)

pat = re.compile(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+([^\n]+)')

def local_import_closure(p):
    queue = ['Challenge', 'Solution', 'R604']
    seen = set()
    while queue:
        m = queue.pop()
        if m in seen:
            continue
        f = p / (m.replace('.', '/') + '.lean')
        assert f.is_file(), m
        seen.add(m)
        for clause in pat.findall(f.read_text()):
            for n in clause.split('--', 1)[0].split():
                if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', n):
                    continue
                k = p / (n.replace('.', '/') + '.lean')
                if k.is_file():
                    queue.append(n)
                else:
                    assert not n.startswith(('R604','Challenge','Solution',
                                             'AngularChallengeVocabulary')), (m,n)
                    # Remaining imports belong to pinned Lean / Mathlib.
    assert seen == {str(f.relative_to(p)).removesuffix('.lean').replace('/', '.')
                    for f in p.rglob('*.lean')}
    return seen

projects = sorted((root/'groups').iterdir()) + [root/'angular-refinement']
assert len(projects) == 10
all_targets = set()
for p in projects:
    verify_manifest(p,'SOURCE-SHA256SUMS')
    names = local_import_closure(p)
    cfg = json.loads((p/'comparator.json').read_text())
    report = json.loads((root/'verification'/(p.name+'.json')).read_text())
    toolchain = (p/'lean-toolchain').read_text().strip()
    lake = tomllib.loads((p/'lakefile.toml').read_text())
    assert toolchain == 'leanprover/lean4:v4.38.0-rc2'
    assert lake['require'][0]['rev'] == 'b388042a3844422c2f0c29bb40a8c3c0595befce'
    assert cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
    assert set(cfg['permitted_axioms']) == {'Quot.sound','Classical.choice','propext'}
    assert cfg['theorem_names'] == report['targets']
    assert not all_targets.intersection(report['targets'])
    all_targets.update(report['targets'])
    assert set(report['kernel_reports'].values()) == {'success'}
    assert set(report['statement_comparison'].values()) == {'success'}
    # No solution module imports the independent Challenge contract.
    for n in names - {'Challenge','AngularChallengeVocabulary'}:
        f = p/(n.replace('.', '/')+'.lean')
        for clause in pat.findall(f.read_text()):
            assert not any(x.startswith(('Challenge','AngularChallengeVocabulary'))
                           for x in clause.split('--',1)[0].split()), n
    print(f'{p.name}: {len(names)} Lean files; {len(report["targets"])} targets; source and recorded verdict hashes OK')
assert len(all_targets) == 39
rows = list(csv.DictReader((root/'STATEMENT-ALIGNMENT.tsv').open(), delimiter='\t'))
assert {r['theorem'] for r in rows} == all_targets and len(rows) == 39
assert len({r['original_group'] for r in rows[:-1]}) == 17
summary = json.loads((root/'verification/SUMMARY.json').read_text())
assert (summary['numbered_environments'], summary['section_level_groups'],
        summary['original_cold_comparison_targets'],
        summary['supplemental_angular_official_from_export_targets']) == (14,3,38,1)
assert not summary['all_39_cold']
print('Distribution manifest:', verify_manifest(root, 'MANIFEST.sha256'), 'files')
print('PASS: source organization and evidence-summary integrity; no new formal proof replay performed.')

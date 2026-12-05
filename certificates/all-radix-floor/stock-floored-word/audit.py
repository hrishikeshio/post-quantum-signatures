"""Audit the stock floored-word export against pinned Mathlib only."""

from hashlib import file_digest
import json
from pathlib import Path
import subprocess
import sys

from full_lean.export import Export, audit, qualified
from verify_full_lean import ALLOWED_AXIOMS, PRIMITIVES


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def main():
    out, verifier = map(Path, sys.argv[1:])
    candidate_path = out / 'candidate.ndjson'
    baseline_path = out / 'baseline.ndjson'
    plan = out / 'baseline-plan.json'
    modules = {'Init'}
    sources = {}
    for line in (out / 'sources.sha256').read_text().splitlines():
        recorded, name = line.split(maxsplit=1)
        path = Path(name)
        if digest(path) != recorded:
            raise ValueError(f'Source changed: {path.name}')
        sources[path.name] = recorded
        modules.update(line.split()[1] for line in path.read_text(encoding='utf-8-sig').splitlines()
                       if line.startswith('import Mathlib.'))
    plan.write_text(json.dumps({'imports': sorted(modules), 'exports': [str(candidate_path)]}), encoding='utf-8')
    with baseline_path.open('wb') as stream:
        subprocess.run(['lake', 'env', 'lean', '--run', str(verifier/'lean/full_lean/ExportBaseline.lean'), str(plan)],
                       stdout=stream, check=True)
    candidate, baseline = Export.read(candidate_path), Export.read(baseline_path)
    if not all(qualified(n) in baseline.constants for n in PRIMITIVES + ALLOWED_AXIOMS):
        raise ValueError('Missing pinned primitive or axiom')
    target = 'StockFlooredWord.minima'
    trusted, reachable, axioms = audit(candidate, baseline, target, ALLOWED_AXIOMS)
    required = {'FloorSizes.minima', 'FloorUpper.twoLayer', 'FloorUpper.oneLayer',
                'StockFlooredWord.notCheap', 'StockFlooredWord.stock_implies_deployment'}
    if not all(qualified(n) in reachable and qualified(n) not in trusted for n in required):
        raise ValueError('A research dependency was missing or trusted')
    report = {'result': 'pass', 'scope': 'standalone export and Mathlib-only dependency/axiom audit',
              'theorem': target, 'source_hashes': sources, 'export_sha256': digest(candidate_path),
              'export_bytes': candidate_path.stat().st_size, 'baseline_sha256': digest(baseline_path),
              'baseline_declarations': len(baseline.constants), 'reachable_declarations': len(reachable),
              'untrusted_reachable_declarations': len(reachable - trusted.keys()), 'axioms': axioms,
              'protocol': subprocess.check_output(['git', '-C', verifier, 'rev-parse', 'HEAD'], text=True).strip(),
              'mathlib': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
              'lean': subprocess.check_output(['lean', '--version'], text=True).strip()}
    (out / 'audit.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

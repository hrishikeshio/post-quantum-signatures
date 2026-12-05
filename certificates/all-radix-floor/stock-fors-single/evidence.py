"""Generate or combine standalone receipts for StockFors.results."""

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


TARGET = 'StockFors.results'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
KERNELS = {'leanchecker', 'leanchecker-paranoid', 'lean4lean', 'nanoda', 'con-leche', 'con-ron'}
DEP_SHA = 'be17111faf6715ab4840481e371d446a0e56dd9151b0bf88263709bca68227da'
ARCHIVE_SHA = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
PROTOCOL = '5c34c5d6d50e8e4da0932cbbf3d692315ea662f7'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ALLOWED_IMPORTS = {
    'Mathlib.Algebra.BigOperators.Group.Finset.Basic', 'Mathlib.Algebra.Order.Floor.Div',
    'Mathlib.Combinatorics.Enumerative.Stirling', 'Mathlib.Data.Nat.Choose.Basic',
    'Mathlib.Data.Nat.Choose.Bounds', 'Mathlib.Data.Sym.Card', 'Mathlib.Tactic',
}


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def save(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8', newline='\n')
    tmp.replace(path)


def read(path):
    return json.loads(path.read_bytes())


def bundle_receipts(archive, members):
    tmp = archive.with_suffix('.tmp')
    with ZipFile(tmp, 'w') as zipped:
        for name in sorted(members):
            zipped.writestr(ZipInfo(name), members[name], compress_type=ZIP_DEFLATED)
    with ZipFile(tmp) as zipped:
        require(zipped.testzip() is None and sorted(zipped.namelist()) == sorted(members),
                'Kernel receipt archive has missing, extra, or damaged members')
        for name, expected in members.items():
            require(zipped.read(name) == expected, f'Archive member {name} differs from receipt')
    tmp.replace(archive)
    return {'file': archive.name, 'bytes': archive.stat().st_size, 'sha256': digest(archive),
            'members': {name: hashlib.sha256(content).hexdigest() for name, content in sorted(members.items())}}


def make_plan(dep, output):
    modules = {line.split()[1] for line in dep.read_text(encoding='utf-8-sig').splitlines()
               if line.startswith('import ')}
    require(modules == ALLOWED_IMPORTS, 'The baseline must load only the pinned Mathlib imports')
    save(output / 'baseline-plan.json', {'imports': sorted({'Init'} | modules),
        'exports': [str((output / 'candidate.ndjson').resolve())]})


def run_audit(dep, output):
    from full_lean.export import Export, audit, qualified
    from verify_full_lean import ALLOWED_AXIOMS, PRIMITIVES

    require(set(ALLOWED_AXIOMS) == AXIOMS, 'Unexpected verifier allowlist')
    baseline_path, candidate_path = output / 'baseline.ndjson', output / 'candidate.ndjson'
    baseline, candidate = Export.read(baseline_path), Export.read(candidate_path)
    require(all(qualified(name) in baseline.constants for name in PRIMITIVES + ALLOWED_AXIOMS),
            'Pinned primitive or axiom missing from baseline')
    trusted, reachable, axioms = audit(candidate, baseline, TARGET, ALLOWED_AXIOMS)
    untrusted = {name for name in reachable if name not in trusted}
    for declaration in ('GasOnlyBytes.porsSingle20', 'GasOnlyBytes.porsMinima',
                        'ForsSide.FS.lower', 'ForsSide.GasWitness.capped_s20f',
                        'ForsSide.GasWitness.capped_a20f'):
        key = qualified(declaration)
        require(key in untrusted and key not in baseline.constants,
                f'Expected checked research dependency {declaration}')
    report = {'result': 'pass', 'theorem': TARGET, 'baseline_scope': 'pinned Mathlib and Lean only',
              'protocol_revision': PROTOCOL, 'mathlib_revision': MATHLIB, 'lean_revision': LEAN,
              'dependency_source_sha256': digest(dep), 'candidate_sha256': digest(candidate_path),
              'baseline_sha256': digest(baseline_path), 'baseline_declarations': len(baseline.constants),
              'reachable_declarations': len(reachable), 'untrusted_reachable_declarations': len(untrusted),
              'dependency_exports_trusted': [], 'allowed_axioms': ALLOWED_AXIOMS, 'axioms': axioms}
    save(output / 'audit.json', report)
    print(json.dumps(report, indent=2))


def compose(dep, output):
    here = Path(__file__).resolve().parent
    target_sha = digest(here / 'StockFors.lean')
    candidate, baseline = output / 'candidate.ndjson', output / 'baseline.ndjson'
    source_hashes = (output / 'sources.sha256').read_text().splitlines()
    require([line.split()[0] for line in source_hashes] == [target_sha, DEP_SHA], 'Source digests disagree')
    audit_path, kernels_path = output / 'audit.json', output / 'kernels/report.json'
    audit, kernels = read(audit_path), read(kernels_path)
    require(audit['result'] == kernels['result'] == 'pass', 'Baseline and all six kernels must pass')
    require(audit['theorem'] == TARGET and audit['dependency_source_sha256'] == digest(dep)
            and audit['baseline_sha256'] == digest(baseline)
            and audit['mathlib_revision'] == MATHLIB and audit['lean_revision'] == LEAN
            and audit['protocol_revision'] == PROTOCOL and not audit['dependency_exports_trusted'],
            'Baseline report does not match the inputs')
    require(digest(candidate) == audit['candidate_sha256'] == kernels['candidate_sha256']
            and kernels['source_sha256'] == target_sha, 'Kernels and baseline reference different evidence')
    require(kernels['candidate_bytes'] == candidate.stat().st_size and set(audit['axioms']) == AXIOMS
            and set(kernels['allowed_axioms']) == AXIOMS and set(kernels['checks']) == KERNELS,
            'Axioms, proof size, or checker set differs')
    require(kernels['lean_release_archive_sha256'] == ARCHIVE_SHA and LEAN in kernels['toolchain_id']
            and kernels['protocol_revision_for_cli'] == PROTOCOL, 'Unexpected release runner provenance')
    require(kernels['runner_sha256'] == digest(output / 'one-worker-runner.py')
            == digest(here / 'standalone_kernels.py'), 'Runner changed')
    require(kernels['limits']['virtual_address_space_bytes'] == 24 * 1024**3
            and len(kernels['limits']['cpu_affinity']) == 1, 'Unexpected replay limits')
    members = {'baseline/audit.json': audit_path.read_bytes(), 'kernels/report.json': kernels_path.read_bytes()}
    records = {**kernels['checks'], 'lean-version': kernels['toolchain_probe']}
    for name, record in records.items():
        require(record['exit_code'] == 0 and 'error' not in record, f'{name} did not pass')
        if name.startswith('con-'):
            require({'--verified', '--jobs=1'} <= set(record['command']), f'{name} worker mode mismatch')
        for kind in ('stdout', 'stderr'):
            log = record[kind]
            require(log['file'] == f'{name}.{kind}', f'Unexpected {name} {kind} file name')
            path = output / 'kernels' / log['file']
            data = path.read_bytes()
            require(log['bytes'] == len(data) and log['sha256'] == hashlib.sha256(data).hexdigest(),
                    f'{name} {kind} does not match the receipt')
            members[f'kernels/{log["file"]}'] = data
    archive = bundle_receipts(here / 'kernel-receipts.zip', members)
    save(here / 'minima-evidence.json', {'result': 'pass', 'theorem': TARGET,
        'scope': 'standalone six-kernel release replay and fresh Mathlib-only baseline audit',
        'source_sha256': target_sha, 'dependency_source_sha256': DEP_SHA,
        'protocol': PROTOCOL, 'lean': LEAN, 'mathlib': MATHLIB,
        'kernels': list(kernels['checks']), 'axioms': audit['axioms'],
        'export_sha256': audit['candidate_sha256'], 'export_bytes': kernels['candidate_bytes'],
        'baseline_sha256': audit['baseline_sha256'], 'baseline_audit_sha256': digest(audit_path),
        'kernel_report_sha256': digest(kernels_path), 'archives': archive,
        'audit': audit, 'replay': kernels})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('plan', 'audit', 'compose'))
    parser.add_argument('input', type=Path, help='GasOnlyMinima.lean')
    parser.add_argument('output', type=Path, help='directory containing replay artifacts')
    args = parser.parse_args()
    require(digest(args.input) == DEP_SHA, 'Untrusted source dependency differs from its pin')
    {'plan': make_plan, 'audit': run_audit, 'compose': compose}[args.mode](
        args.input, args.output)


if __name__ == '__main__':
    main()

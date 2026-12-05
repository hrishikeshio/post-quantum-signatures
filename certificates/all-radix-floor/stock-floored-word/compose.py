"""Package exact baseline and release-kernel evidence for the stock floored-word theorem."""

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


TARGET = 'StockFlooredWord.minima'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
KERNELS = {'leanchecker', 'leanchecker-paranoid', 'lean4lean', 'nanoda', 'con-leche', 'con-ron'}
ARCHIVE = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def require(condition, description):
    if not condition:
        raise ValueError(description)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='replay artifact directory')
    parser.add_argument('--recovery', type=Path, action='append', default=[], help='separate retry receipt directory')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    out = args.output
    audit_bytes = (out / 'audit.json').read_bytes()
    audit = json.loads(audit_bytes)
    proof = out / 'candidate.ndjson'
    proof_hash = file_sha(proof)
    require(audit['result'] == 'pass' and audit['theorem'] == TARGET and set(audit['axioms']) == AXIOMS,
            'The selected theorem must pass the Mathlib-only audit')
    require(audit['export_sha256'] == proof_hash and audit['export_bytes'] == proof.stat().st_size
            and audit['baseline_sha256'] == file_sha(out/'baseline.ndjson'), 'Audit digests disagree')
    source_hash = file_sha(here / 'StockFlooredWord.lean')
    require(audit['source_hashes']['StockFlooredWord.lean'] == source_hash, 'Selected source differs')

    members = {'baseline/audit.json': audit_bytes}
    passed = {}
    runner_hash = file_sha(here / 'standalone_kernels.py')
    for index, directory in enumerate([out/'kernels', *args.recovery]):
        prefix = 'kernels' if index == 0 else f'kernel-recovery-{index}'
        report_bytes = (directory / 'report.json').read_bytes()
        report = json.loads(report_bytes)
        require(report['candidate_sha256'] == proof_hash and report['candidate_bytes'] == proof.stat().st_size
                and report['source_sha256'] == source_hash and report['runner_sha256'] == runner_hash,
                'A checker used a different input or runner')
        require(report['lean_release_archive_sha256'] == ARCHIVE
                and report['protocol_revision_for_cli'] == audit['protocol']
                and report['toolchain_id'] == audit['lean'] and set(report['allowed_axioms']) == AXIOMS
                and len(report['limits']['cpu_affinity']) == 1, 'Unexpected release replay settings')
        members[f'{prefix}/report.json'] = report_bytes
        for name, record in {**report['checks'], 'lean-version': report['toolchain_probe']}.items():
            for stream in ('stdout', 'stderr'):
                log = record[stream]
                require(log['file'] == f'{name}.{stream}', 'Unexpected log path')
                data = (directory / log['file']).read_bytes()
                require(sha(data) == log['sha256'] and len(data) == log['bytes'], 'Checker log digest mismatch')
                members[f'{prefix}/{log["file"]}'] = data
            if name in KERNELS and record['exit_code'] == 0 and 'error' not in record:
                require(not name.startswith('con-') or {'--verified', '--jobs=1'} <= set(record['command']),
                        'CON verification or worker mode changed')
                program = Path(record['command'][0]).name
                passed[name] = {'report': f'{prefix}/report.json', 'limits': report['limits'],
                                'binary_sha256': report['binary_sha256'][program], **record}
    require(set(passed) == KERNELS, 'Missing successful kernel checks')

    archive = here / 'kernel-receipts.zip'
    tmp = archive.with_suffix('.tmp')
    with ZipFile(tmp, 'w') as zipped:
        for name in sorted(members):
            zipped.writestr(ZipInfo(name), members[name], compress_type=ZIP_DEFLATED)
    with ZipFile(tmp) as zipped:
        require(zipped.testzip() is None and sorted(zipped.namelist()) == sorted(members), 'Archive integrity failure')
        require(all(zipped.read(name) == data for name, data in members.items()), 'Archive changed a receipt')
    tmp.replace(archive)
    evidence = {**audit, 'scope': 'standalone six-kernel release replay and Mathlib-only audit',
                'source_sha256': source_hash, 'lean_release_archive_sha256': ARCHIVE,
                'kernels': list(passed), 'successful_kernel_checks': passed,
                'audit_sha256': sha(audit_bytes), 'runner_sha256': runner_hash,
                'kernel_receipts': {'sha256': file_sha(archive),
                                    'members': {name: sha(data) for name, data in sorted(members.items())}}}
    (here / 'minima-evidence.json').write_text(json.dumps(evidence, indent=2)+'\n', encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()

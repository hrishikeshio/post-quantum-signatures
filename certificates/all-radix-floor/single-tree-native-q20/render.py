"""Prepare and audit a no-dependency v2 native bundle for the full-word one-tree q20 PORS lower bound."""

import hashlib
import json
from pathlib import Path
import sys

from full_lean.bundle import assemble, load_closure, theorem
from full_lean.export import Export, audit, qualified, semantics
from verify_full_lean import ALLOWED_AXIOMS, PRIMITIVES


HERE = Path(__file__).resolve().parent
IMPORTS = ['Mathlib.Data.Nat.Choose.Bounds', 'Mathlib.Tactic']


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main(mode,out):
    artifact = out/'artifact.json'
    proof_path = out/'candidate.ndjson'
    baseline_path = out/'baseline.ndjson'
    full = (HERE/'FullWordPors.lean').read_bytes()
    if mode=='prepare':
        source = '\n'.join(line for line in full.decode().splitlines() if not line.startswith(('import ','#print ')))
        bundle = dict(version=2,imports=IMPORTS,source=source.strip()+'\n',
                      theorem='oneTreeFullWordPors20',dependencies=[])
        artifact.write_text(json.dumps(bundle,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    raw=artifact.read_bytes()
    root,_,_=load_closure(raw,json.dumps({'version':1,'artifacts':[]},indent=2).encode())
    target=theorem(root)
    if mode=='prepare':
        code,imports=assemble([root])
        (out/'Candidate.lean').write_bytes(code+f'\n#print axioms {target}\n'.encode())
        (out/'plan.json').write_text(json.dumps(dict(imports=imports,exports=[str(proof_path)])),encoding='utf-8')
        (out/'targets').write_text('\n'.join([target,*PRIMITIVES,*ALLOWED_AXIOMS])+'\n',encoding='utf-8')
        print(f'Bundle {len(raw)} bytes, source {len(root["bundle"]["source"].encode())} bytes, target {target}')
    elif mode=='check':
        proof, baseline = Export.read(proof_path), Export.read(baseline_path)
        assert all(qualified(n) in baseline.constants for n in PRIMITIVES+ALLOWED_AXIOMS)
        trusted,reachable,axioms=audit(proof,baseline,target,ALLOWED_AXIOMS)
        statement,statement_hash,definition_hash,_=semantics(proof,target,trusted)
        proof_fields = json.dumps({'proof': raw.decode('utf-8'), 'formal_statement': statement},
                                  ensure_ascii=False, separators=(',', ':')).encode('utf-8')
        report=dict(result='pass',scope='local native bundle assembly, trust-zero compile and rendered Mathlib audit',
                    native_proof_and_statement_json_bytes=len(proof_fields),
                    bundle_bytes=len(raw),bundle_sha256=digest(raw),source_sha256=digest(full),
                    bundle_source_bytes=len(root['bundle']['source'].encode()),
                    candidate_source_sha256=digest((out/'Candidate.lean').read_bytes()),target=target,
                    statement_bytes=len(statement.encode()),statement_hash=statement_hash,definitions_hash=definition_hash,
                    axioms=axioms,reachable=len(reachable),proof_bytes=proof_path.stat().st_size,
                    export_sha256=digest(proof_path.read_bytes()),baseline_sha256=digest(baseline_path.read_bytes()))
        (out/'render.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(report,indent=2))
    else:
        raise ValueError(mode)


if __name__=='__main__': main(sys.argv[1],Path(sys.argv[2]))

#!/usr/bin/env python3
"""Replay the archived seed-257 Lean proof in formal-conjectures' pinned environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
manifest = json.loads((here / 'manifest.json').read_text())
fc = Path(os.environ['OMA_FC']).resolve()
pin = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
if pin != manifest['formal_conjectures']:
    sys.exit('OMA_FC must point at formal-conjectures commit ' + manifest['formal_conjectures'])
subprocess.run(['lake','build','FormalConjectures.ErdosProblems.1052'],cwd=fc,check=True)
paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=fc, text=True).strip()
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=fc, text=True).strip()
sources = here / 'src'
for item in manifest['modules']:
    path = sources / item['source']
    if hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
        sys.exit('Source digest mismatch: ' + item['source'])
with tempfile.TemporaryDirectory(prefix='seed257-olean-') as work:
    env = dict(os.environ, LEAN_PATH=work+os.pathsep+paths)
    for i,item in enumerate(manifest['modules'],1):
        source = sources / item['source']
        out = (Path(work) / item['source']).with_suffix('.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        print(f"[{i}/{len(manifest['modules'])}] {item['module']}",flush=True)
        subprocess.run([lean,'-j1','-R',str(sources),'-o',str(out),str(source)],cwd=fc,env=env,check=True)
    audit = Path(work)/'AuditSeed257.lean'
    audit.write_text('import '+manifest['root_module']+'\nexample : '+manifest['target']+' := @OMA.solution\n#print axioms OMA.solution\n')
    audit_log = subprocess.check_output([lean,'-j1',str(audit)],cwd=fc,env=env,text=True,stderr=subprocess.STDOUT)
    print(audit_log,end='')
    match = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]+)\]",audit_log)
    if not match or set(re.split(r',\s*',match.group(1))) != {'propext','Classical.choice','Quot.sound'}:
        sys.exit('Unexpected axiom audit')
print('Verified the seed-257 gap against the specified upstream target.')
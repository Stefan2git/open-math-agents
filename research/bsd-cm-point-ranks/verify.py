#!/usr/bin/env python3
"""Replay the archived BSD rank and point results in formal-conjectures' pinned environment."""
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

paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=fc, text=True).strip()
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=fc, text=True).strip()
sources = here / 'src'
for item in manifest['modules']:
    path = sources / item['source']
    if hashlib.sha256(path.read_bytes()).hexdigest() != item['sha256']:
        sys.exit('Source digest mismatch: ' + item['source'])
with tempfile.TemporaryDirectory(prefix='bsd-points-olean-') as work:
    env = dict(os.environ, LEAN_PATH=work+os.pathsep+paths)
    for i,item in enumerate(manifest['modules'],1):
        source = sources / item['source']
        out = (Path(work) / item['source']).with_suffix('.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        print(f"[{i}/{len(manifest['modules'])}] {item['module']}",flush=True)
        subprocess.run([lean,'-j1','-R',str(sources),'-o',str(out),str(source)],cwd=fc,env=env,check=True)

    audit=Path(work)/'CheckFinal.lean'
    audit.write_text('import '+manifest['root_module']+'\n'+'\n'.join('#print axioms '+n for n in manifest['audits'])+'\n')
    log=subprocess.check_output([lean,'-j1',str(audit)],cwd=fc,env=env,text=True,stderr=subprocess.STDOUT)
    print(log,end='')
    for n in manifest['audits']:
        m=re.search(re.escape("'"+n+"' depends on axioms: [")+r'([^\]]+)\]',log)
        if not m or set(m[1].split(', '))!={'propext','Classical.choice','Quot.sound'}:
            sys.exit('Unexpected axiom audit for '+n)
print('Verified all recorded results.',flush=True)

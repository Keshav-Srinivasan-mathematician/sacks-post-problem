"""Check the packaged files, the Lean import boundary and the pinned dependencies.

Run with Python 3.9+ from any working directory. No downloads or subprocesses.
"""
from pathlib import Path
from hashlib import sha256
import json
import re

PROJECT = Path(__file__).resolve().parents[1]

def check(msg, test):
    if not test:
        raise SystemExit("Failed: " + msg)

seals = {}
for line in (PROJECT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
    digest, rel = line.split('  ', 1)
    p = (PROJECT / rel).resolve()
    check(rel, p.is_relative_to(PROJECT) and p.is_file())
    check(rel, rel not in seals and sha256(p.read_bytes()).hexdigest() == digest)
    seals[rel] = digest
print(f'All {len(seals)} recorded hashes match.')

cfg = (PROJECT / 'lakefile.toml').read_text(encoding='utf-8')
groups = cfg.split('[[lean_lib]]')[1:]
libs = {section.splitlines()[1].split('"')[1]:
        json.loads(section.split('roots = ')[1].splitlines()[0]) for section in groups}
core = set(libs['FourPermutationsDNC'])
extra = set(libs.get('FourConsequences', []))
root_src = {p.stem:p for p in PROJECT.glob('*.lean')}
archive = {'.'.join(p.relative_to(PROJECT/'MartinInput').with_suffix('').parts):p
           for p in (PROJECT/'MartinInput').rglob('*.lean')}
check('library coverage', core.isdisjoint(extra) and core | extra == set(root_src))
check('archive coverage', len(archive) == (103 if extra else 0))
check('archive disjoint', set(root_src).isdisjoint(archive))
modules = {**root_src, **archive}
for name, path in modules.items():
    check(name, path.relative_to(PROJECT).as_posix() in seals)
    s = path.read_text(encoding='utf-8-sig')
    check(name+' forbidden declarations', not re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide)\b',s))
    imps = re.findall(r'^import\s+(\S+)',s,re.MULTILINE)
    allowed = core if name in core else archive if name in archive else modules
    for dep in imps:
        check(name+' import '+dep, dep.startswith('Mathlib.') or dep in allowed)
    if name == 'FourStatement':
        check(name, all(dep.startswith('Mathlib.') for dep in imps))
    if name in ('FourPageOne','FourConeStatement'):
        check(name, imps == ['FourStatement'])
    if name == 'FourExampleStatement':
        check(name, imps == ['FourPageOne'])
manifest = json.loads((PROJECT / 'lake-manifest.json').read_bytes())
revs = {p['name']:p['rev'] for p in manifest['packages']}
check('mathlib revision', revs['mathlib']=='308445d7985027f538e281e18df29ca16ede2ba3')
check('dependency types', all(p['type']=='git' for p in manifest['packages']))
print(f'{len(core)} core modules, {len(extra)} further modules, {len(archive)} supplied modules.')
print('Source checks passed. Build and replay the Lean files to check the proofs.')

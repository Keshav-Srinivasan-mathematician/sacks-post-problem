"""Write a single-file version of the core, with mathlib imports only.

From the project root, run
    python review/combine.py path/to/FourPermutationsStandalone.lean
The destination should be outside the project's module search path.
"""
from pathlib import Path
import json
import re
import sys

if len(sys.argv) != 2:
    sys.exit(__doc__)

here = Path(__file__).resolve().parent
root = here.parent
target = Path(sys.argv[1])
cfg = (root/'lakefile.toml').read_text(encoding='utf-8')
modules = json.loads(cfg.split('roots = ', 1)[1].splitlines()[0])
assert modules[-1] == 'FourPermutationsDNC'
# Put the independent statement before the local library.
modules.remove('FourStatement')
modules.insert(0, 'FourStatement')
modules.remove('FourPageOne')
modules.insert(1, 'FourPageOne')

intro = """/-!
# Four permutations and diagonal noncomputability

Single-file proof of Theorems A and B and the negative solution to
Sacks's degree-invariant Post problem. Lean 4.21.0, mathlib v4.21.0.
Run "lake env lean FourPermutationsStandalone.lean" in a mathlib project.

Read FourStatement and PageOne at the start, and FourDNC.page_one,
FourDNC.both_dichotomies,
FourDNC.four_permutations_dnc and FourDNC.negative_sacks at the end.
DncFoundation is extracted from the earlier local SacksPostChecks
development with its previous conclusions removed. Section headers
correspond to the modules in the accompanying Lake project. This file
contains all proofs in the core. The extra cone results are separate.
-/
"""
imports = []
bodies = []
for i, name in enumerate(modules):
    source = (root/(name+'.lean')).read_text(encoding='utf-8-sig')
    body = []
    for line in source.splitlines():
        if line.startswith('import '):
            dep = line.split()[1]
            if dep.startswith('Mathlib.'):
                if dep not in imports:
                    imports.append(dep)
            elif dep not in modules[:i]:
                sys.exit(f'Unexpected import {dep} in {name}')
        else:
            body.append(line)
    part = '\n'.join(body).strip()
    extra = '\nend' if name == 'FourStatement' else ''
    label = 'Part' + name
    bodies.append(f'/-! ## {name}.lean -/\nsection {label}\n\n{part}{extra}\n\nend {label}\n')
text = '\n'.join('import '+d for d in imports)+'\n\n'+intro+'\n'+'\n'.join(bodies)
assert not re.search(r'\b(?:admit|sorry|sorryAx|axiom|native_decide)\b', text)
target.parent.mkdir(parents=True, exist_ok=True)
target.write_bytes(text.encode('utf-8'))
print(f'{len(modules)} modules, {len(imports)} mathlib imports, {len(text.splitlines())} lines')

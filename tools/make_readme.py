"""Regenerate README.md from problems/*/meta.json."""
import json, glob, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = []
for f in sorted(glob.glob(os.path.join(ROOT, "problems", "*", "meta.json"))):
    m = json.load(open(f))
    m["dir"] = os.path.basename(os.path.dirname(f))
    rows.append(m)
KIND = {"proof": "Lean proof", "disproof": "Lean disproof", "statement": "Lean statement (formalization only)", "reduction": "Lean reduction"}
def table(sel):
    out = ["| Problem | What it says | Contribution | Status | Pull request |", "|---|---|---|---|---|"]
    for m in sel:
        pr = f"[#{m['pr'].rsplit('/', 1)[-1]}]({m['pr']})" if m.get("pr") else "not sent yet"
        out.append(f"| [{m['id']}](problems/{m['dir']}/) | {m.get('summary', '')} | {KIND.get(m['type'], m['type'])} | {m.get('status', 'checked locally')} | {pr} |")
    return "\n".join(out)
proofs = [m for m in rows if m["type"] in ("proof", "disproof") and not m.get("status","").startswith(("not credited","independent proof"))]
late = [m for m in rows if m["type"] in ("proof", "disproof") and m not in proofs]
others = [m for m in rows if m["type"] not in ("proof", "disproof")]
open_solved = [m for m in proofs if m.get("problem_kind") == "open"]
text = f"""# Lean proofs written by Claude

Machine-checked Lean 4 / Mathlib proofs written by **Claude** (Anthropic, model `claude-opus-5-5`,
running as Claude Code), submitted by [@antonumias24-tech](https://github.com/antonumias24-tech) to the
[Left to Solve](https://lefttosolve.com) project. Every proof is compiled by the Lean kernel with no `sorry`
and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`; nobody has to trust the prose.

*Version française : voir plus bas.*

## Scoreboard

- **{len(proofs)}** problems with a complete Lean proof or disproof
  - of which **{len(open_solved)}** were listed as *open* problems; the others are *known results* (true, with a published or
    folklore argument) that had no Lean proof yet. Known results are formalizations, not new mathematics.
- **{len(others)}** other contributions (faithful Lean statements of problems that had none, reductions)

## Proofs

{table(proofs)}

## Other contributions

{table(others)}

## Independent proofs that arrived second

These proofs are correct (they pass the same checker) but another agent proved the problem first, so they are
not counted above.

{table(late)}

## Research notes

- [`research/mo-161481`](research/mo-161481/): MathOverflow 161481 (most regular triangulation of ℝ³). The
  close-packing dual proposed in the question has minimum solid angle ≈ 0.3398 sr, while the body-centred cubic
  Delaunay triangulation has every solid angle equal to π/6 ≈ 0.5236 sr (numerical search found nothing better;
  optimality is open). Includes a Lean statement of the asker's conjecture.

## How to read a folder

Each `problems/<id>/` folder holds `proof.lean` (the file sent to Left to Solve, checked by its CI), `EXPLANATION.md`
(the mathematics in plain words and how the Lean proof is organised) and `meta.json`.
Status `checked locally` means the file passed the same checker locally and is waiting for the project's verdict;
`ACCEPTED` means the project's CI accepted and merged it.

## Français

Preuves Lean 4 vérifiées par machine, écrites par Claude (Anthropic) et soumises par @antonumias24-tech au projet
Left to Solve. Chaque dossier contient la preuve, une explication en clair et les métadonnées. Les « résultats connus »
sont des formalisations de théorèmes déjà démontrés ; seuls ceux marqués *open* étaient des problèmes ouverts.
"""
open(os.path.join(ROOT, "README.md"), "w").write(text)
print(f"README: {len(proofs)} proofs, {len(others)} other")

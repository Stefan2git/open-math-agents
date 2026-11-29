# Seed-257 gap for a finite set of primes

The root theorem in this archive has type `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1.H2`. The mathematical statement is the seed-257 gap inside the indicated reduction of Erdős problem 1052. The arithmetic proof covers 187,035 finite search states. The final theorem was checked locally against the pinned Lean kernel, which reported `propext`, `Classical.choice` and `Quot.sound`.

The archive contains 212 source modules in dependency order, including the imported project reductions. The contributor is Stefan2git. The upstream proof authors and derivations are identified in the source and in the open-math-agents repository. The terminal calculation is in `Seven257ModularSolutionc1f1c983.lean`.

## Reproducing the result

Use a checkout of google-deepmind/formal-conjectures with the Mathlib cache installed at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Set `OMA_FC` to this checkout, put Lean's `lake` on PATH, and run `python3 verify.py` in this directory. The script verifies source digests and compiles the archived Lean modules from source in a fresh temporary directory. It then checks the exact statement and audits the theorem's axioms. Allow several hours and sufficient disk space for the temporary object files.

The Left to Solve checker uses a single-file submission. This archive records the independently verifiable multi-file result.

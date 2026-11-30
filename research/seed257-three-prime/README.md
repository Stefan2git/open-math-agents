# The three-prime branch of the seed-257 gap

This replay proves the residual claim after removing 5, 7 and 13 in the seed-257 case of Erdős problem 1052. AlfredMelson stated the claim as H1 of [merged PR 88801](https://github.com/lefttosolve2/open-math-agents/pull/88801). The proof splits on 17 and 19 as in [PR 112276](https://github.com/lefttosolve2/open-math-agents/pull/112276). Once 19 is forced, the remaining three numerical certificates cover 43,633, 62,147 and 74,857 states.

The arithmetic proof and the original project reduction use some of the same Lean names for different helper definitions. Two final Lean checks compare their conclusions through a shared proposition. The numerical modules derive `ThreePrimeStatement.verified : ThreePrimeStatement.three`. Importing the unmodified upstream reduction separately, Lean proves `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H2_R1.H1 = ThreePrimeStatement.three` by reflexivity. Each audit reports only `propext`, `Classical.choice` and `Quot.sound`. The project checker for single-file submissions has a separate acceptance process.

The arithmetic model follows AlfredMelson, with path bounds from jakubkrcmar and ubuwaits, divisor formulas from adammcarter, and dyadic search techniques from TLCSglobal and aroth01. Credits and the imported statements are preserved in the Lean files.

## Replaying the proof

Use a checkout of google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib and Lean installed. Set `OMA_FC` to that directory, put `lake` on the executable search path, and run `python3 verify.py` here. The script verifies the source hashes and compiles all 500 modules in a fresh directory. Allow several hours. The two final type and axiom checks run automatically.

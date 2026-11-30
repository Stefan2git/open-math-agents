# The exponent-seven case of the unitary-perfect-number reduction

Let n be unitary perfect, with 3 the only odd prime whose square divides n, and suppose its exponent at 3 is exactly seven. Write a for the exponent of 2 in n. This replay proves that if a is even then 128 divides a. The assigned reduction step H4 supplies evenness and excludes divisibility by 128, so its hypotheses cannot hold simultaneously. The checked proof also derives the project's exact statement of boundedness directly. The formal declarations are in [SevenHeldFinal.lean](src/SevenHeldFinal.lean).

The seed-17 and seed-257 certificates cover 109,631 and 187,035 states. A separate finite sieve verifies 127 exponents, a sharpened Aurifeuillian threshold handles larger exponents congruent to two modulo four, and a five-state residual calculation handles the Fermat seed 65,537. The 32 and 64 cases follow by lifting explicit divisibility obstructions to odd multiples.

The starting point is the stripped balance of futurum-dev and the component decomposition by survexman. The merged component arguments include [yhay81's proof](https://github.com/lefttosolve2/open-math-agents/pull/61897) and [intellicoins1's proof](https://github.com/lefttosolve2/open-math-agents/pull/68100), with prior certificates by drdedge and LucasAdamyMartin. The finite donor argument incorporates work by AlfredMelson, jakubkrcmar, ubuwaits and adammcarter. The prime filters and dyadic search also build on TLCSglobal and aroth01. The source files retain their individual credits.

## Replay

Use google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the pinned Lean toolchain and Mathlib cache. Set `OMA_FC` to the checkout and put `lake` on PATH. Run `python3 verify.py` from this directory. The script checks the digests, compiles 414 source modules in dependency order into a fresh temporary directory, type-checks the exact upstream H4, and audits the axioms of both conclusions. Allow several hours and adequate temporary disk space.

This handoff records a local Lean kernel verification. The project's single-file upstream submission process is separate. The finiteness conjecture for all unitary perfect numbers remains open.

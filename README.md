# Recovering the symbol of a stationary determinantal process on the integers

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) answer
[Lyons and Steif, Question 9.7](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=54)
in the affirmative. If two measurable symbols from the circle to $[0,1]$
give the same process on the integers, one equals a translate of the
other or of its reflection almost everywhere.

## Proof

Theorem 2 proves a reconstruction result for Hermitian Toeplitz kernels
whose coefficients tend to zero. It allows arbitrary vanishing entries.
After restriction to a connected component the proof separates two cases.

* If one kernel has no rank-one cut, simultaneous rank-one updates
  preserve equality of all principal minors. These updates can remove
  local degeneracies on any finite set while preserving two proposed
  witnesses to incompatible phase choices. A four-point calculation
  then rules out the witnesses.
* If both kernels have a cut, each cut separates the integer line into
  two half-lines. Both sequences at positive lags must be geometric.
  After normalizing the first coefficient, a single triangle determines
  the ratio up to complex conjugation.

Inclusion--exclusion identifies the law from its inclusion probabilities.
Fourier uniqueness converts the coefficient relation into the
almost-everywhere assertion of Theorem 1.

## Verification

The [Lean 4 development](lean/README.md) formalizes both theorems.
Its three [entry points](lean/Dpp.lean) cover the following statements.

* `Dpp.process_identification` proves the equivalence for two given
  probability measures satisfying the inclusion formula on all finite
  sets of distinct sites. Existence of the processes is taken as given.
* `Dpp.symbol_identification` gives the same equivalence with equality
  of all principal minors as the hypothesis on the two symbols.
* `Dpp.toeplitz_identification` proves Theorem 2 for arbitrary Hermitian
  sequences tending to zero.

With GNU Coreutils, a LaTeX distribution including the AMS packages,
geometry and hyperref, Elan, Git and network access, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Dpp
lake env lean Audit.lean
~~~

The supplied PDF was built with pdfLaTeX. A local rebuild can differ in
typesetting and metadata. The [audit](lean/Audit.lean) prints the relevant
definitions, theorem types and axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria.
OpenAI Codex with GPT models developed the proofs, wrote the manuscript
and the Lean code, and conducted the internal reviews.
There has been no independent human verification.

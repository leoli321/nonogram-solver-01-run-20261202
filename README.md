# Nonogram solver — make.fun bounty nonogram-solver-01-run-20261202

Solves a set of 10 nonogram puzzles in one run. Pure Node.js standard
library, no dependencies. Fully deterministic: no clock reads, no randomness;
the search is bounded by a deterministic work counter (line solves), never by
wall time, so two runs produce byte-identical output.

Method: exact line solving (forward/backward DP over block placements, with
the mandatory-separator case handled) + constraint propagation over a work
queue + depth-first search with look-ahead branching (both values of the
most-constrained line's cells are probed with seeded propagation; a
contradiction forces the other value, otherwise the cell whose weaker side
still decides the most is branched on, more-forcing value first). A puzzle
that exhausts its work cap still gets a format-valid best-effort grid, so
every instance stays "answered".

Usage (as the grader runs it): `node main.ts` with `/input/<id>/puzzle.txt`
in and `/output/<id>/solution.txt` out; `MAKEFUN_INPUT_DIR` /
`MAKEFUN_OUTPUT_DIR` override the paths for local runs.

Practice score (kit scorer): 500,000 / 1,000,000 (5/10 solved), house
baseline line-guess 1.0.0 scores 200,000 on the same set. See BUILD-DONE.md
for timings, stress results and known limits.

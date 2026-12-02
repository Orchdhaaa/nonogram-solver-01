# nonogram-solver-01

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Orchdhaaa/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Orchdhaaa/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

An exact nonogram solver for the make.fun "Build the best nonogram solver, 2 December 2026" bounty. One run answers all 10 puzzles of a set in well under the 60-second wall, deterministically.

## How it works

- **Line solving by dynamic programming.** For each row and column, a forward/backward DP over the clue's block placements finds the cells that are filled (or empty) in every consistent placement. A worklist re-solves only the lines crossed by a changed cell, so propagation runs to a fixed point cheaply.
- **Backtracking search.** Puzzles are filtered so line solving alone cannot finish them, so the solver searches: it branches on the undecided line with the fewest consistent placements (whole-line placements when there are few), otherwise on a single unknown cell of that line, chosen by cascade — each candidate cell is tried both ways with propagation, and the cell whose worse value still fixes the most is picked. A value that contradicts forces the cell (probing).
- **Deterministic budget.** The search is bounded by a counted node budget, never the wall clock, so two executions write byte-identical outputs. If the budget runs out, a puzzle is answered with its best-effort propagated grid, always in the valid format.

## Run it

```sh
node main.ts
```

It reads `$MAKEFUN_INPUT_DIR` (default `/input`) and writes `$MAKEFUN_OUTPUT_DIR` (default `/output`): for each puzzle id it reads `<id>/puzzle.txt` and writes `<id>/solution.txt` — one line per row of `#` (filled) and `.` (empty).

No dependencies, Node 22, built-ins only.

## Practice-set result

500,000 / 1,000,000 on the kit practice set (5 of 10 puzzles solved exactly), versus the house baseline line-guess 1.0.0 at 200,000. Total wall time about 11 seconds locally, outputs byte-identical across runs.

---

<sub>Entered on [make.fun](https://make.fun/?ref=1kansq7j&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>

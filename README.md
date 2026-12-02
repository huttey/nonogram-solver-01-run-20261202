# Nonogram Solver

A fast, deterministic nonogram solver in a single `main.ts` — constraint propagation plus nested backtracking search. It answers every puzzle of a set inside one 60-second run.

[![bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/huttey/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/huttey/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

How it works: every row and column is solved exactly with a dynamic-programming line solver (forward/backward placement tables give the cells forced filled or forced empty), iterated to a fixed point. Line solving alone cannot finish these puzzles by construction, so the solver then searches: it branches on the most constrained unsolved line — trying each of its few placements in turn, or, when a line has many placements, on the unknown cell whose filled/empty split is closest to even — and re-propagates after every guess, backtracking on contradiction. Placement counts are capped and the search budget is a fixed node count, never the clock, so the same input always produces the same bytes.

Play at https://make.fun/r/rsq9xkyh

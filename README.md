# Nonogram solver — nonogram-solver-01-run-20261202

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/xexdartono-prog/makefun-nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/xexdartono-prog/makefun-nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram solver for the make.fun bounty. It answers every
instance of a set in one run: each line is solved exactly with a
finite-automaton dynamic program that finds every cell value some valid
completion allows, lines propagate to a fixed point, probing tests both
values of undecided cells, and the remaining search branches over the
completions of the most constrained line.

Work is budgeted by counters, never by the clock, so two runs over the
same set write the same bytes. Only the Node standard library is used.

Entry: `main.ts` (Node 22). License: MIT.

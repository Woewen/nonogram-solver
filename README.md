# Nonogram solver

Entry for make.fun `nonogram-solver-01-run-20261202` — "Build the best
nonogram solver". One program, `main.ts` (Node 22, no dependencies),
answers all 10 instances of a set in one run.

## Method (original implementation)

1. **Exact DP line solving** — every row and column is solved exactly
   with a forward/backward dynamic program over its block clues; the
   cells every consistent placement agrees on are fixed. Iterated to
   a fixed point with dirty-line propagation.
2. **Probing** — every unknown cell is tried filled and empty (with
   propagation); a value that contradicts is ruled out, and the cells
   both trials agree on are fixed. Repeated until a full pass moves
   nothing.
3. **Depth-first search** — branches on the first unknown cell of the
   row or column with the fewest unknown cells, with propagation at
   every node.

All work is counted in line solves, never the wall clock, so two runs
on the same set write identical bytes. Work is budgeted per puzzle
(small puzzles first, so their points are banked before the shared
budget goes to the big ones). A puzzle the budget does not finish is
answered with its partial grid (unknown cells as `.`), which is valid
format and earns 0 for that instance instead of breaking the run.

## Practice result (kit `grade-local`, `--driver process`)

- Score **600,000** (i001–i006 solved, i007–i010 unsolved — the 60–70
  tier leaves line solving almost nothing to grip, and probing
  deduces nothing there either).
- House baseline `line-guess 1.0.0` scores **200,000** on the same set.
- Runtime ~11 s of the 60 s wall on this machine.

## Files

- `main.ts` — the solver (the whole entry besides the licence).
- `LICENSE` — the kit starter's licence, unchanged.

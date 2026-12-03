// Nonogram solver — original implementation by Muse for Wen (@woewen).
//
// Method: exact DP line solving to a fixed point, then full probing
// (every unknown cell tried both ways, contradictions and agreements
// applied), then depth-first search with propagation at every node.
// The search branches on the first unknown cell of the row or column
// with the fewest unknown cells. All work is counted in line solves
// (never the wall clock), so two runs on the same set write the same
// bytes. A puzzle the budget does not finish is answered with its
// partial grid (unknown cells written '.'), which is valid format
// and earns 0 for that instance instead of breaking the whole run.
//
// Usage (as the grader runs it): node /bot/main.ts
//   reads  /input/<id>/puzzle.txt   (or $MAKEFUN_INPUT_DIR)
//   writes /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR)

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };
type Status = 'solved' | 'stuck' | 'contradiction' | 'over';
type Budget = { work: number; limit: number };

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): number[] => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + h!).map(clue);
  const cols = lines.slice(1 + h!, 1 + h! + w!).map(clue);
  return { w: w!, h: h!, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver. Reusable scratch buffers (no allocation per call):
// L <= 128, k <= 64 are far above anything the competition draws (<= 70).
// ---------------------------------------------------------------------------
const LMAX = 128;
const KMAX = 64;
const _emptyBefore = new Int32Array(LMAX + 1);
const _filledBefore = new Int32Array(LMAX + 1);
const _fwd = new Uint8Array((KMAX + 1) * (LMAX + 1));
const _bwd = new Uint8Array((KMAX + 1) * (LMAX + 2));
const _canEmpty = new Uint8Array(LMAX);
const _fillMark = new Int32Array(LMAX + 1);
const _rowBuf = new Int8Array(LMAX);
const _rowOut = new Int8Array(LMAX);
const _colBuf = new Int8Array(LMAX);
const _colOut = new Int8Array(LMAX);

/**
 * Solve one line exactly: `line` (UNKNOWN/FILLED/EMPTY) against `clue`.
 * Writes the cells every consistent placement agrees on into `out`
 * (a cell that may be either stays UNKNOWN) and returns true, or
 * returns false when no placement fits (a contradiction).
 */
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length;
  const k = clue.length;
  for (let i = 0; i < L; i++) {
    _emptyBefore[i + 1] = _emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    _filledBefore[i + 1] = _filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => _emptyBefore[b] - _emptyBefore[a] === 0;
  const noFilled = (a: number, b: number): boolean => _filledBefore[b] - _filledBefore[a] === 0;

  const W1 = L + 1;
  for (let i = 0; i <= L; i++) _fwd[i] = noFilled(0, i) ? 1 : 0;
  // The scratch tables are reused across calls: clear the cells the
  // recurrences read but never write (first column of fwd, last column
  // of bwd), or stale 1s from an earlier line leak in.
  for (let j = 1; j <= k; j++) _fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 1; i <= L; i++) {
      let ok = _fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = _fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && _fwd[(j - 1) * W1 + s - 1] === 1;
      }
      _fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (_fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  for (let i = 0; i <= L; i++) _bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) _bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && _bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = _bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && _bwd[(j + 1) * W2 + e + 1] === 1;
      }
      _bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }

  for (let c = 0; c < L; c++) _canEmpty[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (_fwd[j * W1 + c] === 1 && _bwd[j * W2 + c + 1] === 1) {
        _canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let c = 0; c <= L; c++) _fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? _fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && _fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? _bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && _bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      _fillMark[s]++;
      _fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += _fillMark[c];
    const f = run > 0;
    const e = _canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

function lineClueOf(cells: Int8Array): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a: number[], b: number[]): boolean {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

/** Whether a grid with no unknown cell satisfies every clue. */
function verify(p: Puzzle, grid: Int8Array): boolean {
  const { w: W, h: H } = p;
  for (let y = 0; y < H; y++) {
    if (!sameClue(lineClueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) _colBuf[y] = grid[y * W + x]!;
    if (!sameClue(lineClueOf(_colBuf.subarray(0, H)), p.cols[x]!)) return false;
  }
  return true;
}

/**
 * Line solving to a fixed point on `grid` (changed in place), starting
 * from the dirty lines given. Counts line solves in `budget.work` and
 * stops with 'over' once it passes `budget.limit`.
 */
function propagate(
  p: Puzzle,
  grid: Int8Array,
  budget: Budget,
  dirtyRows: Uint8Array,
  dirtyCols: Uint8Array,
): Status {
  const { w: W, h: H } = p;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!dirtyRows[y]) continue;
      dirtyRows[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        _rowBuf[x] = grid[y * W + x]!;
        if (_rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.work > budget.limit) return 'over';
      if (!solveLine(_rowBuf.subarray(0, W), p.rows[y]!, _rowOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (_rowOut[x] !== _rowBuf[x]) {
          grid[y * W + x] = _rowOut[x]!;
          dirtyCols[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dirtyCols[x]) continue;
      dirtyCols[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        _colBuf[y] = grid[y * W + x]!;
        if (_colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++budget.work > budget.limit) return 'over';
      if (!solveLine(_colBuf.subarray(0, H), p.cols[x]!, _colOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (_colOut[y] !== _colBuf[y]) {
          grid[y * W + x] = _colOut[y]!;
          dirtyRows[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function allDirty(p: Puzzle): [Uint8Array, Uint8Array] {
  return [new Uint8Array(p.h).fill(1), new Uint8Array(p.w).fill(1)];
}

/** Line solving on a copy with one cell set: the copy and its status. */
function trial(
  p: Puzzle,
  grid: Int8Array,
  cell: number,
  value: number,
  budget: Budget,
): { grid: Int8Array; status: Status } {
  const g = grid.slice();
  g[cell] = value;
  const { w: W, h: H } = p;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const status = propagate(p, g, budget, dr, dc);
  return { grid: g, status };
}

/**
 * Probing on `grid` (changed in place): line solving, then each unknown
 * cell tried filled and empty; a value that contradicts is ruled out,
 * the cells both trials agree on are set, and it goes on until a full
 * pass moves nothing.
 */
function probe(p: Puzzle, grid: Int8Array, budget: Budget): Status {
  const [dr, dc] = allDirty(p);
  let r = propagate(p, grid, budget, dr, dc);
  if (r !== 'stuck') return r;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (budget.work > budget.limit) return 'over';
      const a = trial(p, grid, cell, FILLED, budget);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(p, grid, cell, EMPTY, budget);
      if (budget.work > budget.limit) return 'over';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          const [dr2, dc2] = allDirty(p);
          const r2 = propagate(p, grid, budget, dr2, dc2);
          if (r2 !== 'stuck') return r2;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

/** The unknown cell to branch on: the first unknown cell of the line with the fewest unknown cells. */
function branchCell(p: Puzzle, grid: Int8Array): number {
  const { w: W, h: H } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

/** DFS on a grid that is already propagated to a fixed point. */
function dfsFromSettled(p: Puzzle, grid: Int8Array, budget: Budget): boolean {
  const cell = branchCell(p, grid);
  if (cell < 0) return verify(p, grid);
  const { w: W, h: H } = p;
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const st = propagate(p, g, budget, dr, dc);
    if (st === 'solved') {
      grid.set(g);
      return true;
    }
    if (st === 'stuck' && dfsFromSettled(p, g, budget)) {
      grid.set(g);
      return true;
    }
    if (budget.work > budget.limit) return false;
  }
  return false;
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += grid[y * p.w + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// Per-puzzle work limits (line solves), by size. The whole set shares
// one 60 s wall on the grader, so the sum is capped as well: small
// puzzles bank their points first, the rest of the budget goes to the
// big ones. A big puzzle's probe pass costs ~20-40k work; a long DFS
// after a failed probe has never solved one in testing (500k work,
// no solution), so big puzzles get a short DFS only. These numbers
// keep the practice set near a third of the wall on a 1-CPU container.
const GLOBAL_WORK_LIMIT = 900000;
let globalWork = 0;

function puzzleLimit(p: Puzzle): number {
  const cells = p.w * p.h;
  if (cells <= 700) return 120000;
  if (cells <= 2200) return 300000;
  return 100000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
// Small puzzles first: bank the certain points, then spend the rest of
// the shared budget on the big ones.
const jobs = ids.map((id) => {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, puzzle };
});
jobs.sort((a, b) => a.puzzle.w * a.puzzle.h - b.puzzle.w * b.puzzle.h);
for (const { id, puzzle } of jobs) {
  const remaining = GLOBAL_WORK_LIMIT - globalWork;
  const limit = Math.max(5000, Math.min(puzzleLimit(puzzle), remaining));
  const budget: Budget = { work: 0, limit };
  const grid = new Int8Array(puzzle.w * puzzle.h);
  const [dr, dc] = allDirty(puzzle);
  let st = propagate(puzzle, grid, budget, dr, dc);
  let solved = st === 'solved';
  if (!solved && st === 'stuck') {
    st = probe(puzzle, grid, budget);
    solved = st === 'solved';
    if (!solved && st === 'stuck') solved = dfsFromSettled(puzzle, grid, budget);
  }
  globalWork += budget.work;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}

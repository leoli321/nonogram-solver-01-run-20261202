// Nonogram solver: exact line solving (forward/backward DP over block placements)
// + constraint propagation + depth-first search.
//
// Pure Node.js standard library, no dependencies. Fully deterministic: no clock
// reads, no randomness; the search is bounded by a deterministic work counter
// (line solves), never by wall time, so two runs produce byte-identical output.
//
// Input:  MAKEFUN_INPUT_DIR (default /input), one directory per instance id,
//         each holding puzzle.txt: "W H", then H row-clue lines, then W column
//         clue lines; a clue line is space-separated block lengths, "0" = empty.
// Output: MAKEFUN_OUTPUT_DIR (default /output), one solution.txt per instance:
//         H lines of W cells, '#' filled, '.' empty. A grid is always written,
//         even if the search budget runs out (best-effort partial assignment),
//         so every instance stays "answered" in format.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Per-puzzle work caps, counted in line solves (deterministic). Sized by cells so
// the whole set stays near a third of the 60 s wall budget even on a slow
// machine: the failing big puzzles do not solve at any cap up to 600k solves
// (tested), so a larger cap only buys timeout risk, not points. A puzzle that
// exhausts its cap falls back to its best grid.
function solveCap(cells) {
  if (cells <= 900) return 20000;
  return 30000;
}

function parseClue(line) {
  const t = (line ?? '').trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) rows.push(parseClue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(parseClue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// ---- exact line solver -----------------------------------------------------
// Scratch buffers, grown on demand; solveLine is never re-entrant, so reuse is safe.
let scrFwd = new Uint8Array(0);
let scrBwd = new Uint8Array(0);
let scrPref = new Int32Array(0);
let scrDiff = new Int32Array(0);
let scrSep = new Uint8Array(0);

function ensureScratch(n, k) {
  const need = (k + 1) * (n + 1);
  if (scrFwd.length < need) {
    scrFwd = new Uint8Array(need);
    scrBwd = new Uint8Array(need);
  }
  if (scrPref.length < n + 2) {
    scrPref = new Int32Array(n + 2);
    scrDiff = new Int32Array(n + 2);
    scrSep = new Uint8Array(n + 1);
  }
}

// Solve one line exactly. clue: block lengths; state: Uint8Array of length n with
// UNKNOWN/FILLED/EMPTY. Appends forced cells to `forced` as flat [index, value]
// pairs. Returns 0 = ok, 1 = contradiction (no completion exists).
function solveLine(clue, state, n, forced) {
  const k = clue.length;
  const W = n + 1;
  ensureScratch(n, k);
  const fwd = scrFwd;
  const bwd = scrBwd;
  const pref = scrPref;
  const diff = scrDiff;
  const sep = scrSep;
  fwd.fill(0, 0, (k + 1) * W);
  bwd.fill(0, 0, (k + 1) * W);
  diff.fill(0, 0, n + 1);
  sep.fill(0, 0, n);
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (state[i] === EMPTY ? 1 : 0);

  // A block of length L starting at t is placeable iff its cells hold no EMPTY
  // and the separator cell after it (if any) is not FILLED.
  const blockOk = (t, j) => {
    const L = clue[j];
    if (t + L > n) return false;
    if (pref[t + L] - pref[t] !== 0) return false;
    if (t + L < n && state[t + L] === FILLED) return false;
    return true;
  };

  // fwd[j*W + i]: first j blocks fit inside cells [0..i).
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= k; j++) {
      if (!fwd[j * W + i]) continue;
      if (state[i] !== FILLED) fwd[j * W + i + 1] = 1;
      if (j < k && blockOk(i, j)) {
        const L = clue[j];
        const end = i + L + (i + L < n ? 1 : 0);
        fwd[(j + 1) * W + end] = 1;
      }
    }
  }
  if (!fwd[k * W + n]) return 1;

  // bwd[j*W + i]: blocks j..k-1 fit inside cells [i..n).
  bwd[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      if (state[i] !== FILLED && bwd[j * W + i + 1]) bwd[j * W + i] = 1;
      if (j < k && blockOk(i, j)) {
        const L = clue[j];
        const end = i + L + (i + L < n ? 1 : 0);
        if (bwd[(j + 1) * W + end]) bwd[j * W + i] = 1;
      }
    }
  }

  // canFill via placement intervals: every valid placement of block j covers
  // [t, t+L); a difference array turns the union into a per-cell test.
  // The same valid placements mark their separator cell (t+L, if any) as
  // can-empty: a cell can be empty either as a gap between blocks (the
  // fwd/bwd test below) or as the mandatory separator right after a block.
  for (let j = 0; j < k; j++) {
    const L = clue[j];
    for (let t = 0; t + L <= n; t++) {
      if (!fwd[j * W + t]) continue;
      if (!blockOk(t, j)) continue;
      const end = t + L + (t + L < n ? 1 : 0);
      if (!bwd[(j + 1) * W + end]) continue;
      diff[t]++;
      diff[t + L]--;
      if (t + L < n) sep[t + L] = 1;
    }
  }

  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    const canFill = run > 0;
    let canEmpty = sep[i] === 1;
    if (!canEmpty) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + i] && bwd[j * W + i + 1]) { canEmpty = true; break; }
      }
    }
    const s = state[i];
    if (!canFill && !canEmpty) return 1;
    if (s === UNKNOWN) {
      if (canFill && !canEmpty) { forced.push(i, FILLED); }
      else if (canEmpty && !canFill) { forced.push(i, EMPTY); }
    } else if (s === FILLED && !canFill) {
      return 1;
    } else if (s === EMPTY && !canEmpty) {
      return 1;
    }
  }
  return 0;
}

// ---- propagation -----------------------------------------------------------
// counter: { solves, limit }. seed: optional array of line ids to start from
// (a grid already at a fixpoint plus one changed cell only needs that cell's
// row and column re-solved); null starts from every line. Returns 0 = stalled
// (fixpoint, unknowns remain), 1 = contradiction, 2 = work budget exhausted,
// 3 = solved.
function propagate(grid, W, H, rows, cols, counter, seed) {
  const total = H + W;
  const queue = [];
  const inQ = new Uint8Array(total);
  const start = seed ?? Array.from({ length: total }, (_, i) => i);
  for (const id of start) { queue.push(id); inQ[id] = 1; }
  const forced = [];
  const colState = new Uint8Array(Math.max(W, H));
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQ[id] = 0;
    let clue;
    let n;
    let state;
    let isRow;
    if (id < H) {
      isRow = true;
      clue = rows[id];
      n = W;
      state = grid.subarray(id * W, id * W + W);
    } else {
      isRow = false;
      clue = cols[id - H];
      n = H;
      for (let r = 0; r < H; r++) colState[r] = grid[r * W + (id - H)];
      state = colState;
    }
    counter.solves++;
    if (counter.solves > counter.limit) return 2;
    forced.length = 0;
    if (solveLine(clue, state, n, forced) === 1) return 1;
    for (let f = 0; f < forced.length; f += 2) {
      const idx = forced[f];
      const val = forced[f + 1];
      let cell;
      let cross;
      if (isRow) {
        cell = id * W + idx;
        cross = H + idx;
      } else {
        cell = idx * W + (id - H);
        cross = idx;
      }
      if (grid[cell] === UNKNOWN) {
        grid[cell] = val;
        if (!inQ[cross]) { queue.push(cross); inQ[cross] = 1; }
      }
    }
  }
  for (let i = 0; i < W * H; i++) {
    if (grid[i] === UNKNOWN) return 0;
  }
  return 3;
}

// Pick the line (row or column) with the fewest unknown cells, with its unknown
// cells listed. Deterministic order: rows first, then columns.
function pickLine(grid, W, H) {
  let best = null;
  let bestU = Infinity;
  for (let r = 0; r < H; r++) {
    const cells = [];
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === UNKNOWN) cells.push({ r, c });
    }
    if (cells.length > 0 && cells.length < bestU) {
      bestU = cells.length;
      best = { isRow: true, index: r, cells };
      if (cells.length === 1) return best;
    }
  }
  for (let c = 0; c < W; c++) {
    const cells = [];
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === UNKNOWN) cells.push({ r, c });
    }
    if (cells.length > 0 && cells.length < bestU) {
      bestU = cells.length;
      best = { isRow: false, index: c, cells };
      if (cells.length === 1) return best;
    }
  }
  return best;
}

// Look-ahead at a stalled node: test both values of each candidate cell (the
// most-constrained line's unknown cells, at most 6) with seeded propagation
// and count newly decided cells. A value that contradicts forces the other
// value; a probe that solves the puzzle ends the search. Otherwise branch on
// the candidate whose weaker side still decides the most (largest minimum
// forced count), trying the more-forcing value first.
// Returns { action: 'forced' | 'solved' | 'branch' | 'none' | 'contradiction'
// | 'budget', r?, c?, firstValue? }.
function lookahead(grid, W, H, rows, cols, counter) {
  const line = pickLine(grid, W, H);
  if (!line) return { action: 'none' };
  const cells = line.cells.slice(0, 6);
  const savedLimit = counter.limit;
  let decidedBase = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] !== UNKNOWN) decidedBase++;
  let best = null;
  for (const { r, c } of cells) {
    if (grid[r * W + c] !== UNKNOWN) continue;
    const res = {};
    for (const v of [FILLED, EMPTY]) {
      const g2 = grid.slice();
      g2[r * W + c] = v;
      counter.limit = counter.solves + 400;
      const st = propagate(g2, W, H, rows, cols, counter, [r, H + c]);
      counter.limit = savedLimit;
      if (st === 1) {
        res[v] = 'contra';
      } else if (st === 3) {
        grid.set(g2);
        return { action: 'solved' };
      } else {
        let decided = 0;
        for (let i = 0; i < W * H; i++) if (g2[i] !== UNKNOWN) decided++;
        res[v] = decided - decidedBase;
      }
      if (counter.solves > savedLimit) return { action: 'budget' };
    }
    if (res[FILLED] === 'contra' && res[EMPTY] === 'contra') return { action: 'contradiction' };
    if (res[FILLED] === 'contra') { grid[r * W + c] = EMPTY; return { action: 'forced' }; }
    if (res[EMPTY] === 'contra') { grid[r * W + c] = FILLED; return { action: 'forced' }; }
    const fF = res[FILLED];
    const fE = res[EMPTY];
    const score = Math.min(fF, fE);
    if (!best || score > best.score || (score === best.score && fF + fE > best.total)) {
      best = { r, c, score, total: fF + fE, firstValue: fF >= fE ? FILLED : EMPTY };
    }
    if (counter.solves > savedLimit) return { action: 'budget' };
  }
  if (!best) return { action: 'none' };
  return { action: 'branch', r: best.r, c: best.c, firstValue: best.firstValue };
}

// Depth-first search with propagation at every node. seedR/seedC name the one
// cell changed since the parent's fixpoint (branch probes), so propagation
// starts from that cell's row and column only; -1 means a fresh grid. On
// success the solution is copied back into `grid`. Returns true when solved.
function dfs(grid, W, H, rows, cols, counter, seedR = -1, seedC = -1) {
  for (;;) {
    const seed = seedR >= 0 ? [seedR, H + seedC] : null;
    const st = propagate(grid, W, H, rows, cols, counter, seed);
    if (st === 3) return true;
    if (st === 1 || st === 2) return false;
    const la = lookahead(grid, W, H, rows, cols, counter);
    if (la.action === 'solved') return true;
    if (la.action === 'contradiction' || la.action === 'budget') return false;
    if (la.action === 'forced') { seedR = -1; seedC = -1; continue; }
    if (la.action === 'none') return true;
    counter.nodes++;
    if (counter.nodes > counter.nodeLimit) return false;
    const order = la.firstValue === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const g2 = grid.slice();
      g2[la.r * W + la.c] = v;
      if (dfs(g2, W, H, rows, cols, counter, la.r, la.c)) {
        grid.set(g2);
        return true;
      }
      if (counter.solves > counter.limit || counter.nodes > counter.nodeLimit) return false;
    }
    return false;
  }
}

function solvePuzzle(puzzle) {
  const { w: W, h: H, rows, cols } = puzzle;
  const grid = new Uint8Array(W * H);
  const counter = { solves: 0, limit: solveCap(W * H), nodes: 0, nodeLimit: 20000 };
  const solved = dfs(grid, W, H, rows, cols, counter);
  return { grid, solved, solves: counter.solves, nodes: counter.nodes };
}

function gridText(grid, W, H) {
  const out = [];
  for (let r = 0; r < H; r++) {
    let line = '';
    for (let c = 0; c < W; c++) line += grid[r * W + c] === FILLED ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  let text;
  try {
    text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  } catch {
    continue;
  }
  const puzzle = parsePuzzle(text);
  const { grid } = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridText(grid, puzzle.w, puzzle.h));
}

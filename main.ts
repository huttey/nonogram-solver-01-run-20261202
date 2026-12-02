// Nonogram solver: exact line solving (forward/backward placement DP)
// iterated to a fixed point, full probing, and nested backtracking search.
// Line solving alone cannot finish these puzzles by construction, so the
// search leg is what beats the house baseline (line solving + at most 100
// flat, non-nested guesses):
//   - probing: every unknown cell is tried filled and empty (each trial
//     re-propagates from just that cell's row and column); a value that
//     contradicts is ruled out and the other trial's whole propagated grid
//     is adopted; when neither contradicts, the cells both trials agree on
//     are forced. Passes repeat until nothing moves.
//   - branching: first unknown cell of the line with the fewest unknowns,
//     filled first, with a full probe after every guess.
// Plain JavaScript (erasable-syntax .ts), Node stdlib only, no network, no
// clock reads. Fully deterministic: the same input gives the same bytes.
// The work budget is a count of line solves, never the wall clock, so a
// cut-off answers identically on every execution.
//
// Input:  /input/<id>/puzzle.txt  ("W H", then H row clues, then W column
//         clues; an empty clue is the line "0").
// Output: /output/<id>/solution.txt, one line per row of '#' / '.'.
// Env MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the directories.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Status codes: 1 solved, 0 stuck, -1 contradiction, -2 work budget spent.
const SOLVED = 1;
const STUCK = 0;
const CONTRADICTION = -1;
const OVER_BUDGET = -2;

// Deterministic work budget, counted in line solves. Small puzzles get a
// generous budget (the practice 44x43 needs ~76k); big puzzles get less,
// since probing barely moves them and a larger budget would only burn wall
// time the whole set shares.
let work = 0;
let workLimit = 0;
let overBudget = false;

function workLimitFor(W, H) {
  return W * H <= 2500 ? 300000 : 60000;
}

// ---------------------------------------------------------------------------
// Line solving (exact DP, reusable scratch buffers)
// ---------------------------------------------------------------------------
let sbCap = 0;
let sbPref = new Uint8Array(0);
let sbSuff = new Uint8Array(0);
let sbFilled = new Int32Array(0);
let sbEmpty = new Int32Array(0);
let sbPoss = new Uint8Array(0);

function ensureScratch(n, m) {
  const need = (m + 1) * (n + 1);
  if (need > sbCap) {
    sbCap = need;
    sbPref = new Uint8Array(need);
    sbSuff = new Uint8Array(need);
  }
  if (n + 1 > sbFilled.length) {
    sbFilled = new Int32Array(n + 1);
    sbEmpty = new Int32Array(n + 1);
    sbPoss = new Uint8Array(n);
  }
}

// Solve one line exactly. clue: block lengths. cells: Uint8Array of
// UNKNOWN/FILLED/EMPTY, mutated in place.
// Returns -1 contradiction, 0 no change, 1 changed.
function solveLine(clue, cells) {
  const n = cells.length;
  const m = clue.length;
  const W1 = n + 1;
  ensureScratch(n, m);
  const filledPref = sbFilled;
  const emptyPref = sbEmpty;
  const pref = sbPref;
  const suff = sbSuff;
  const possFilled = sbPoss;

  filledPref[0] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) {
    filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;

  // pref[i][j]: first i blocks fit in cells [0, j). Stored at i*W1+j.
  for (let j = 0; j <= n; j++) pref[j] = noFilled(0, j) ? 1 : 0;
  for (let i = 1; i <= m; i++) {
    const b = clue[i - 1];
    const base = i * W1;
    const prevBase = (i - 1) * W1;
    for (let j = 0; j <= n; j++) {
      let ok = 0;
      if (j > 0 && cells[j - 1] !== FILLED && pref[base + j - 1]) ok = 1;
      const s = j - b;
      if (s >= 0 && noEmpty(s, j)) {
        if (i === 1) {
          if (pref[s]) ok = 1;
        } else if (s > 0 && cells[s - 1] !== FILLED && pref[prevBase + s - 1]) {
          ok = 1;
        }
      }
      pref[base + j] = ok;
    }
  }
  // suff[i][j]: blocks i..m-1 fit in cells [j, n). Stored at i*W1+j.
  const lastBase = m * W1;
  for (let j = 0; j <= n; j++) suff[lastBase + j] = noFilled(j, n) ? 1 : 0;
  for (let i = m - 1; i >= 0; i--) {
    const b = clue[i];
    const base = i * W1;
    const nextBase = (i + 1) * W1;
    for (let j = n; j >= 0; j--) {
      let ok = 0;
      if (j < n && cells[j] !== FILLED && suff[base + j + 1]) ok = 1;
      const e = j + b;
      if (e <= n && noEmpty(j, e)) {
        if (i === m - 1) {
          if (suff[lastBase + e]) ok = 1;
        } else if (e < n && cells[e] !== FILLED && suff[nextBase + e + 1]) {
          ok = 1;
        }
      }
      suff[base + j] = ok;
    }
  }
  if (!pref[lastBase + n]) return -1;

  // Cells covered by at least one valid placement of some block.
  possFilled.fill(0, 0, n);
  for (let i = 0; i < m; i++) {
    const b = clue[i];
    const base = i * W1;
    const nextBase = (i + 1) * W1;
    for (let s = 0; s + b <= n; s++) {
      if (!noEmpty(s, s + b)) continue;
      let preOk;
      if (i === 0) preOk = pref[s] === 1;
      else preOk = s > 0 && cells[s - 1] !== FILLED && pref[base + s - 1] === 1;
      if (!preOk) continue;
      const e = s + b;
      let sufOk;
      if (i === m - 1) sufOk = suff[lastBase + e] === 1;
      else sufOk = e < n && cells[e] !== FILLED && suff[nextBase + e + 1] === 1;
      if (!sufOk) continue;
      for (let c = s; c < e; c++) possFilled[c] = 1;
    }
  }

  let changed = 0;
  for (let c = 0; c < n; c++) {
    if (cells[c] !== UNKNOWN) continue;
    let possEmpty = 0;
    for (let i = 0; i <= m; i++) {
      if (pref[i * W1 + c] && suff[i * W1 + c + 1]) { possEmpty = 1; break; }
    }
    if (!possFilled[c] && !possEmpty) return -1;
    if (!possFilled[c]) { cells[c] = EMPTY; changed = 1; }
    else if (!possEmpty) { cells[c] = FILLED; changed = 1; }
  }
  return changed;
}

// Whether a fully known grid satisfies every clue.
function verifyGrid(g, W, H, rowClues, colClues) {
  for (let r = 0; r < H; r++) {
    const clue = rowClues[r];
    let run = 0;
    let bi = 0;
    for (let c = 0; c < W; c++) {
      if (g[r * W + c] === FILLED) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    if (bi !== clue.length) return false;
  }
  for (let c = 0; c < W; c++) {
    const clue = colClues[c];
    let run = 0;
    let bi = 0;
    for (let r = 0; r < H; r++) {
      if (g[r * W + c] === FILLED) run++;
      else if (run > 0) {
        if (bi >= clue.length || clue[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    if (bi !== clue.length) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation over the whole grid, from a dirty seed (or all lines).
// Returns SOLVED / STUCK / CONTRADICTION / OVER_BUDGET.
// ---------------------------------------------------------------------------
function propagate(g, W, H, rowClues, colClues, seedRows, seedCols) {
  const buf = new Uint8Array(Math.max(W, H));
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  if (seedRows) rowDirty.set(seedRows); else rowDirty.fill(1);
  if (seedCols) colDirty.set(seedCols); else colDirty.fill(1);
  let anyDirty = true;
  while (anyDirty) {
    anyDirty = false;
    for (let r = 0; r < H; r++) {
      if (!rowDirty[r]) continue;
      rowDirty[r] = 0;
      let unk = 0;
      for (let c = 0; c < W; c++) { buf[c] = g[r * W + c]; if (buf[c] === UNKNOWN) unk++; }
      if (!unk) continue;
      if (++work > workLimit) { overBudget = true; return OVER_BUDGET; }
      const res = solveLine(rowClues[r], buf.subarray(0, W));
      if (res === -1) return CONTRADICTION;
      if (res === 1) {
        for (let c = 0; c < W; c++) {
          if (buf[c] !== g[r * W + c]) { g[r * W + c] = buf[c]; colDirty[c] = 1; }
        }
        anyDirty = true;
      }
    }
    for (let c = 0; c < W; c++) {
      if (!colDirty[c]) continue;
      colDirty[c] = 0;
      let unk = 0;
      for (let r = 0; r < H; r++) { buf[r] = g[r * W + c]; if (buf[r] === UNKNOWN) unk++; }
      if (!unk) continue;
      if (++work > workLimit) { overBudget = true; return OVER_BUDGET; }
      const res = solveLine(colClues[c], buf.subarray(0, H));
      if (res === -1) return CONTRADICTION;
      if (res === 1) {
        for (let r = 0; r < H; r++) {
          if (buf[r] !== g[r * W + c]) { g[r * W + c] = buf[r]; rowDirty[r] = 1; }
        }
        anyDirty = true;
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (g[i] === UNKNOWN) return STUCK;
  return verifyGrid(g, W, H, rowClues, colClues) ? SOLVED : CONTRADICTION;
}

// ---------------------------------------------------------------------------
// Probing: try every unknown cell both ways; rule out contradictions and
// adopt what both trials agree on. Repeats until a full pass moves nothing.
// seedRows/seedCols seed the first propagation (null = all lines).
// Returns SOLVED / STUCK / CONTRADICTION / OVER_BUDGET. Mutates g.
// ---------------------------------------------------------------------------
function probe(g, W, H, rowClues, colClues, seedRows, seedCols) {
  let st = propagate(g, W, H, rowClues, colClues, seedRows, seedCols);
  if (st !== STUCK) return st;
  // On big puzzles, probing can burn the whole budget while forcing almost
  // nothing (the practice 60-70 grids force under 3% of cells a pass). If a
  // pass shows the probe is actually cracking the puzzle (unknowns under
  // 90%), raise the budget so it can finish; if a pass barely moves it
  // after real work, stop probing — the puzzle is resistant and the search
  // is skipped by the caller.
  const total = W * H;
  const big = total > 2500;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < W * H; cell++) {
      if (overBudget) return OVER_BUDGET;
      if (g[cell] !== UNKNOWN) continue;
      const r = (cell / W) | 0;
      const c = cell % W;
      const seedR = new Uint8Array(H);
      const seedC = new Uint8Array(W);
      seedR[r] = 1;
      seedC[c] = 1;

      const gF = g.slice();
      gF[cell] = FILLED;
      const stF = propagate(gF, W, H, rowClues, colClues, seedR, seedC);
      if (stF === SOLVED) { g.set(gF); return SOLVED; }
      if (stF === OVER_BUDGET) return OVER_BUDGET;

      const gE = g.slice();
      gE[cell] = EMPTY;
      const stE = propagate(gE, W, H, rowClues, colClues, seedR, seedC);
      if (stE === SOLVED) { g.set(gE); return SOLVED; }
      if (stE === OVER_BUDGET) return OVER_BUDGET;

      if (stF === CONTRADICTION && stE === CONTRADICTION) return CONTRADICTION;
      if (stF === CONTRADICTION) { g.set(gE); moved = true; continue; }
      if (stE === CONTRADICTION) { g.set(gF); moved = true; continue; }

      // Neither contradicts: force the cells both trials agree on.
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      let changed = false;
      for (let i = 0; i < W * H; i++) {
        if (g[i] === UNKNOWN && gF[i] !== UNKNOWN && gF[i] === gE[i]) {
          g[i] = gF[i];
          dr[(i / W) | 0] = 1;
          dc[i % W] = 1;
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        const st2 = propagate(g, W, H, rowClues, colClues, dr, dc);
        if (st2 !== STUCK) return st2;
      }
    }
    if (big) {
      const u1 = countUnknowns(g);
      if (u1 < 0.9 * total) workLimit = 250000;
      else if (work > 40000 && u1 > 0.97 * total) return STUCK;
    }
  }
  return STUCK;
}

function countUnknowns(g) {
  let n = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) n++;
  return n;
}

// ---------------------------------------------------------------------------
// Search: probe, then branch on the first unknown cell of the line with the
// fewest unknowns. g must already be probed to a fixed point on entry.
// ---------------------------------------------------------------------------
function branchCell(g, W, H) {
  let best = -1;
  let bestCount = Infinity;
  for (let r = 0; r < H; r++) {
    let n = 0;
    let first = -1;
    for (let c = 0; c < W; c++) {
      if (g[r * W + c] === UNKNOWN) { n++; if (first < 0) first = r * W + c; }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      if (n === 1) return best;
    }
  }
  for (let c = 0; c < W; c++) {
    let n = 0;
    let first = -1;
    for (let r = 0; r < H; r++) {
      if (g[r * W + c] === UNKNOWN) { n++; if (first < 0) first = r * W + c; }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
      if (n === 1) return best;
    }
  }
  return best;
}

function search(g, W, H, rowClues, colClues) {
  const cell = branchCell(g, W, H);
  if (cell < 0) return null;
  const r = (cell / W) | 0;
  const c = cell % W;
  for (const v of [FILLED, EMPTY]) {
    if (overBudget) return null;
    const g2 = g.slice();
    g2[cell] = v;
    const seedR = new Uint8Array(H);
    const seedC = new Uint8Array(W);
    seedR[r] = 1;
    seedC[c] = 1;
    const st = probe(g2, W, H, rowClues, colClues, seedR, seedC);
    if (st === SOLVED) return g2;
    if (st !== STUCK) continue;
    const got = search(g2, W, H, rowClues, colClues);
    if (got) return got;
  }
  return null;
}

// ---------------------------------------------------------------------------
// One puzzle
// ---------------------------------------------------------------------------
function solvePuzzle(W, H, rowClues, colClues) {
  work = 0;
  overBudget = false;
  workLimit = workLimitFor(W, H);
  const g = new Uint8Array(W * H); // all UNKNOWN
  const st = probe(g, W, H, rowClues, colClues, null, null);
  let out = null;
  if (st === SOLVED) {
    out = g;
  } else {
    // Fallback: the probed partial grid (well formed either way).
    const fallback = g.slice();
    if (st === STUCK) {
      // A puzzle the probe barely moved is resistant: branching on it
      // burns the shared budget for nothing, so keep the probed grid.
      // Only big puzzles skip the search; small ones are cheap to try.
      const resistant = W * H > 2500 && countUnknowns(g) > 0.95 * W * H;
      const got = resistant ? null : search(g, W, H, rowClues, colClues);
      out = got ?? fallback;
    } else {
      out = fallback;
    }
  }
  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += out[r * W + c] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.length > 0);
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l === '0' ? [] : l.split(' ').map(Number));
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(clue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(clue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function main() {
  for (const id of readdirSync(INPUT_DIR).sort()) {
    let text;
    try {
      text = solvePuzzleSafe(id);
    } catch {
      text = null;
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), text ?? fallbackText(id));
  }
}

function solvePuzzleSafe(id) {
  const raw = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const { W, H, rowClues, colClues } = parsePuzzle(raw);
  return solvePuzzle(W, H, rowClues, colClues);
}

function fallbackText(id) {
  // Last resort: an all-empty grid of the puzzle's size, always well formed.
  try {
    const raw = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    const [W, H] = raw.split('\n')[0].split(' ').map(Number);
    return Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n';
  } catch {
    return '.\n';
  }
}

main();

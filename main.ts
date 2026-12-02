// Exact nonogram solver: line-solving constraint propagation (DP over each
// line's placements, intersected to forced cells, driven by a worklist so
// only lines crossed by a changed cell are re-solved) plus deterministic
// backtracking search over whole-line placements.
//
// One run answers every puzzle under the input dir (i001..i010): each
// <id>/puzzle.txt holds "W H", then H row-clue lines, then W column-clue
// lines ("0" = no blocks). It writes <id>/solution.txt: H lines of W cells,
// '#' filled and '.' empty.
//
// Determinism: every choice is a fixed function of the input. The search is
// bounded by a deterministic node budget (counted search nodes, never the
// wall clock), so two executions write identical bytes. If the budget runs
// out, the puzzle is answered with its best-effort propagated grid (unknown
// cells written '.'), which is always in the valid format.
//
// Node 22, no dependencies, built-ins only. Written from scratch for the
// make.fun nonogram-solver-01 competition.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Deterministic search budget, counted in backtracking nodes over the whole
// set. Calibrated so the practice set finishes far inside the 60 s wall
// while a harder final set still degrades to valid partial answers.
const NODE_BUDGET_TOTAL = 4000;
const NODE_BUDGET_PER_PUZZLE = 1200;
// A line with more placements than this is not used as a branching line.
const PLACEMENT_CAP = 2048;
// Whole-line branching only up to this many placements; above it, branch
// on a single cell of the line instead (branching factor 2).
const LINE_BRANCH_MAX = 8;

function parsePuzzle(text) {
  const lines = text.split('\n');
  const first = lines[0].trim().split(/\s+/);
  const w = Number(first[0]);
  const h = Number(first[1]);
  const clue = (s) => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = new Array(h);
  for (let y = 0; y < h; y++) rows[y] = clue(lines[1 + y]);
  const cols = new Array(w);
  for (let x = 0; x < w; x++) cols[x] = clue(lines[1 + h + x]);
  return { w, h, rows, cols };
}

function gridText(grid, w, h) {
  const out = new Array(h);
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === FILLED ? '#' : '.';
    out[y] = s;
  }
  return out.join('\n') + '\n';
}

// Scratch buffers reused across line-solve calls (calls are sequential, so
// sharing is safe): avoids millions of small allocations inside the search.
const SCRATCH = {
  dp: new Uint8Array(0),
  sf: new Uint8Array(0),
  cnt: new Float64Array(0),
  emptyPref: new Int16Array(0),
  filledPref: new Int16Array(0),
  forced: new Int8Array(0),
  diff: new Int16Array(0),
};
function growU8(a, n) {
  if (a.length < n) return new Uint8Array(n);
  return a;
}
function growF64(a, n) {
  if (a.length < n) return new Float64Array(n);
  return a;
}
function growI16(a, n) {
  if (a.length < n) return new Int16Array(n);
  return a;
}
function growI8(a, n) {
  if (a.length < n) return new Int8Array(n);
  return a;
}

// ---------------------------------------------------------------------------
// Line solving by dynamic programming.
//
// dp[i][j]: the first j blocks can be placed inside cells [0, i), consistent
// with the known cells. sf[i][j]: blocks j..k-1 can be placed inside cells
// [i, n). A cell is forced filled when it is covered by a block in every
// consistent placement, forced empty when it is covered in none. Returns
// null on contradiction, otherwise the forced cells (UNKNOWN where free).
//
// All inner "is this span clear of known-empty cells" tests are O(1) via a
// prefix sum over known-empty cells, and the can-fill test marks every
// feasible block start into a difference array, so a line costs O(k*n).
// ---------------------------------------------------------------------------
function lineForced(clue, known) {
  const n = known.length;
  const k = clue.length;
  const W = k + 1;
  // emptyPref[i] = number of known-empty cells in [0, i).
  SCRATCH.emptyPref = growI16(SCRATCH.emptyPref, n + 1);
  const emptyPref = SCRATCH.emptyPref;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
  const spanClear = (a, b) => emptyPref[b] - emptyPref[a] === 0;

  SCRATCH.dp = growU8(SCRATCH.dp, (n + 1) * W);
  SCRATCH.sf = growU8(SCRATCH.sf, (n + 1) * W);
  const dp = SCRATCH.dp;
  const sf = SCRATCH.sf;
  dp[0] = 1;
  for (let j = 1; j <= k; j++) dp[j] = 0; // row 0: no blocks fit in zero cells
  for (let j = 0; j < k; j++) sf[n * W + j] = 0; // row n: blocks left, no cells
  for (let i = 1; i <= n; i++) {
    const base = i * W;
    const prev = (i - 1) * W;
    dp[base] = dp[prev] !== 0 && known[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (known[i - 1] !== FILLED && dp[prev + j] !== 0) {
        v = 1;
      } else {
        const b = clue[j - 1];
        if (i >= b && spanClear(i - b, i)) {
          if (i - b === 0) {
            if (j === 1) v = 1;
          } else if (known[i - b - 1] !== FILLED && dp[(i - b - 1) * W + (j - 1)] !== 0) {
            v = 1;
          }
        }
      }
      dp[base + j] = v;
    }
  }
  if (dp[n * W + k] === 0) return null;

  sf[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * W;
    const next = (i + 1) * W;
    sf[base + k] = known[i] !== FILLED && sf[next + k] !== 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (known[i] !== FILLED && sf[next + j] !== 0) {
        v = 1;
      } else {
        const b = clue[j];
        if (i + b <= n && spanClear(i, i + b)) {
          if (i + b === n) {
            if (j + 1 === k) v = 1;
          } else if (known[i + b] !== FILLED && sf[(i + b + 1) * W + (j + 1)] !== 0) {
            v = 1;
          }
        }
      }
      sf[base + j] = v;
    }
  }

  // canFill via difference array: for every feasible start s of block j,
  // mark [s, s + clue[j]) as coverable.
  SCRATCH.diff = growI16(SCRATCH.diff, n + 1);
  const diff = SCRATCH.diff;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!spanClear(s, s + b)) continue;
      const preOk = s === 0 ? j === 0 : (known[s - 1] !== FILLED && dp[(s - 1) * W + j] !== 0);
      if (!preOk) continue;
      const sufOk = s + b === n
        ? j + 1 === k
        : (known[s + b] !== FILLED && sf[(s + b + 1) * W + (j + 1)] !== 0);
      if (!sufOk) continue;
      diff[s]++;
      diff[s + b]--;
    }
  }

  // NOTE: the returned array is shared scratch: the caller must consume it
  // before the next lineForced call (propagate does).
  SCRATCH.forced = growI8(SCRATCH.forced, n);
  const forced = SCRATCH.forced;
  forced.fill(UNKNOWN, 0, n);
  let cover = 0;
  for (let p = 0; p < n; p++) {
    cover += diff[p];
    const canFill = cover > 0;
    let canEmpty = false;
    if (known[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (dp[p * W + j] !== 0 && sf[(p + 1) * W + j] !== 0) { canEmpty = true; break; }
      }
    }
    if (!canEmpty && !canFill) return null;
    if (canFill && !canEmpty) forced[p] = FILLED;
    else if (canEmpty && !canFill) forced[p] = EMPTY;
  }
  return forced.subarray(0, n);
}

// Enumerate every placement of a line consistent with the known cells, in
// deterministic (lexicographic, earliest-start-first) order. Returns null
// when the count would exceed cap. The cell right after a block is its
// separator and must be empty, so a block may not be placed where the next
// cell is known filled (unless the block ends the line).
function enumeratePlacements(clue, known, cap) {
  const n = known.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(n);
  // Feasibility tables (same DP as lineForced) prune the recursion so only
  // prefixes that can complete to a placement are explored: without them a
  // constraint near the end of the line makes the search wander a huge
  // prefix space before finding any valid placement.
  const W = k + 1;
  SCRATCH.emptyPref = growI16(SCRATCH.emptyPref, n + 1);
  SCRATCH.filledPref = growI16(SCRATCH.filledPref, n + 1);
  const emptyPref = SCRATCH.emptyPref;
  const filledPref = SCRATCH.filledPref;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === FILLED ? 1 : 0);
  }
  const spanClear = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  SCRATCH.dp = growU8(SCRATCH.dp, (n + 1) * W);
  SCRATCH.sf = growU8(SCRATCH.sf, (n + 1) * W);
  const dp = SCRATCH.dp;
  const sf = SCRATCH.sf;
  dp[0] = 1;
  for (let j = 1; j <= k; j++) dp[j] = 0;
  for (let j = 0; j < k; j++) sf[n * W + j] = 0;
  for (let i = 1; i <= n; i++) {
    const base = i * W;
    const prev = (i - 1) * W;
    dp[base] = dp[prev] !== 0 && known[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (known[i - 1] !== FILLED && dp[prev + j] !== 0) {
        v = 1;
      } else {
        const b = clue[j - 1];
        if (i >= b && spanClear(i - b, i)) {
          if (i - b === 0) {
            if (j === 1) v = 1;
          } else if (known[i - b - 1] !== FILLED && dp[(i - b - 1) * W + (j - 1)] !== 0) {
            v = 1;
          }
        }
      }
      dp[base + j] = v;
    }
  }
  if (dp[n * W + k] === 0) return [];
  sf[n * W + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * W;
    const next = (i + 1) * W;
    sf[base + k] = known[i] !== FILLED && sf[next + k] !== 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (known[i] !== FILLED && sf[next + j] !== 0) {
        v = 1;
      } else {
        const b = clue[j];
        if (i + b <= n && spanClear(i, i + b)) {
          if (i + b === n) {
            if (j + 1 === k) v = 1;
          } else if (known[i + b] !== FILLED && sf[(i + b + 1) * W + (j + 1)] !== 0) {
            v = 1;
          }
        }
      }
      sf[base + j] = v;
    }
  }
  // suffixMin[j] = cells needed for blocks j..k-1 including the separators
  // between them (none after the last block).
  const suffixMin = new Array(k + 1).fill(0);
  for (let j = k - 1; j >= 0; j--) {
    suffixMin[j] = clue[j] + (j + 1 < k ? 1 + suffixMin[j + 1] : 0);
  }

  function rec(j, pos) {
    if (out.length >= cap) return;
    if (j === k) {
      for (let p = pos; p < n; p++) {
        if (known[p] === FILLED) return;
      }
      out.push(cur.slice());
      return;
    }
    const b = clue[j];
    // The block must start early enough to leave room for the rest.
    const lastStart = n - suffixMin[j];
    for (let s = pos; s <= lastStart; s++) {
      // Cells [pos, s) must be empty in this placement: if any is known
      // filled, every later start keeps it in the gap, so stop.
      if (filledPref[s] - filledPref[pos] > 0) break;
      if (!spanClear(s, s + b)) continue;
      // Separator cell after the block must be empty (or the line ends).
      if (s + b < n && known[s + b] === FILLED) continue;
      // Prefix (blocks before j) and suffix (blocks after j) must be
      // completable; this prunes prefixes that can never finish.
      const preOk = s === 0 ? j === 0 : (known[s - 1] !== FILLED && dp[(s - 1) * W + j] !== 0);
      if (!preOk) continue;
      const sufOk = s + b === n
        ? j + 1 === k
        : (known[s + b] !== FILLED && sf[(s + b + 1) * W + (j + 1)] !== 0);
      if (!sufOk) continue;
      for (let p = s; p < s + b; p++) cur[p] = FILLED;
      rec(j + 1, s + b + 1);
      for (let p = s; p < s + b; p++) cur[p] = EMPTY;
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out.length >= cap ? null : out;
}

// Count the placements of a line consistent with the known cells, capped at
// limit (counts above the limit are reported as limit). Same DP as
// lineForced, but counting: used to pick the branching line cheaply, without
// enumerating every undecided line's placements.
function countPlacements(clue, known, limit) {
  const n = known.length;
  const k = clue.length;
  const W = k + 1;
  SCRATCH.emptyPref = growI16(SCRATCH.emptyPref, n + 1);
  const emptyPref = SCRATCH.emptyPref;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
  const spanClear = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  SCRATCH.cnt = growF64(SCRATCH.cnt, (n + 1) * W);
  const cnt = SCRATCH.cnt;
  cnt[0] = 1;
  for (let j = 1; j <= k; j++) cnt[j] = 0;
  for (let i = 1; i <= n; i++) {
    const base = i * W;
    const prev = (i - 1) * W;
    cnt[base] = known[i - 1] !== FILLED ? cnt[prev] : 0;
    for (let j = 1; j <= k; j++) {
      let v = known[i - 1] !== FILLED ? cnt[prev + j] : 0;
      const b = clue[j - 1];
      if (i >= b && spanClear(i - b, i)) {
        if (i - b === 0) {
          if (j === 1) v += 1;
        } else if (known[i - b - 1] !== FILLED) {
          v += cnt[(i - b - 1) * W + (j - 1)];
        }
      }
      cnt[base + j] = v > limit ? limit : v;
    }
  }
  const total = cnt[n * W + k];
  return total > limit ? limit : total;
}

// ---------------------------------------------------------------------------
// Propagation: a worklist of lines to (re-)solve. A line is queued when one
// of its cells changes, so only lines crossed by a change are re-solved.
// `seeds` (line indices: rows 0..h-1, cols h..h+w-1) starts the worklist;
// null seeds every line (the first call on a fresh grid). Mutates grid;
// returns false on contradiction.
// ---------------------------------------------------------------------------
function propagate(grid, w, h, rows, cols, seeds) {
  const line = new Int8Array(Math.max(w, h));
  const total = w + h;
  const inQueue = new Uint8Array(total);
  const queue = [];
  const seedList = seeds === null || seeds === undefined
    ? null
    : seeds;
  if (seedList === null) {
    for (let i = 0; i < total; i++) {
      queue.push(i);
      inQueue[i] = 1;
    }
  } else {
    for (const v of seedList) {
      if (!inQueue[v]) {
        queue.push(v);
        inQueue[v] = 1;
      }
    }
  }
  let head = 0;
  while (head < queue.length) {
    const v = queue[head++];
    inQueue[v] = 0;
    if (v < h) {
      const y = v;
      for (let x = 0; x < w; x++) line[x] = grid[y * w + x];
      const forced = lineForced(rows[y], line.subarray(0, w));
      if (forced === null) return false;
      for (let x = 0; x < w; x++) {
        if (forced[x] !== UNKNOWN && grid[y * w + x] === UNKNOWN) {
          grid[y * w + x] = forced[x];
          const cv = h + x;
          if (!inQueue[cv]) {
            queue.push(cv);
            inQueue[cv] = 1;
          }
        }
      }
    } else {
      const x = v - h;
      for (let y = 0; y < h; y++) line[y] = grid[y * w + x];
      const forced = lineForced(cols[x], line.subarray(0, h));
      if (forced === null) return false;
      for (let y = 0; y < h; y++) {
        if (forced[y] !== UNKNOWN && grid[y * w + x] === UNKNOWN) {
          grid[y * w + x] = forced[y];
          if (!inQueue[y]) {
            queue.push(y);
            inQueue[y] = 1;
          }
        }
      }
    }
  }
  return true;
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === UNKNOWN) return false;
  }
  return true;
}

// Choose the branching cell by cascade: for each unknown cell of the most
// constrained line, try both values with propagation on a copy and count
// how many cells each value fixes. A value that contradicts forces the
// cell to the other value (probing, applied in place); a cell whose both
// values contradict proves this node dead. The cell whose worse value still
// fixes the most is picked, so either branch makes real progress -- plain
// propagation fixes almost nothing per guess on these puzzles, and an
// arbitrary first-unknown-cell choice thrashes. Returns null on
// contradiction, otherwise { cell, tryFirst }.
function chooseBranchCell(grid, w, h, rows, cols, bestLine) {
  const countKnown = (g) => {
    let k = 0;
    for (let i = 0; i < g.length; i++) if (g[i] !== UNKNOWN) k++;
    return k;
  };
  // Candidate cells: the unknown cells of the most constrained line,
  // capped so the cascade evaluation stays cheap per node.
  const cells = [];
  if (bestLine !== null) {
    if (bestLine.isRow) {
      for (let x = 0; x < w && cells.length < 6; x++) {
        if (grid[bestLine.index * w + x] === UNKNOWN) cells.push(bestLine.index * w + x);
      }
    } else {
      for (let y = 0; y < h && cells.length < 6; y++) {
        if (grid[y * w + bestLine.index] === UNKNOWN) cells.push(y * w + bestLine.index);
      }
    }
  }
  if (cells.length === 0) {
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) { cells.push(i); break; }
    }
  }
  if (cells.length === 0) return { cell: -1, tryFirst: FILLED };
  let bestCell = -1;
  let bestWorst = -1;
  let bestTotal = -1;
  let bestFirst = FILLED;
  let forcings = 0;
  for (const cell of cells) {
    if (grid[cell] !== UNKNOWN) continue;
    const y = Math.floor(cell / w);
    const x = cell % w;
    const seeds = [y, h + x];
    let knownFilled = -1;
    let knownEmpty = -1;
    let trial = grid.slice();
    trial[cell] = FILLED;
    if (propagate(trial, w, h, rows, cols, seeds)) {
      knownFilled = countKnown(trial);
    }
    trial = grid.slice();
    trial[cell] = EMPTY;
    if (propagate(trial, w, h, rows, cols, seeds)) {
      knownEmpty = countKnown(trial);
    }
    if (knownFilled < 0 && knownEmpty < 0) return null;
    if (knownFilled < 0) {
      grid[cell] = EMPTY;
      if (!propagate(grid, w, h, rows, cols, seeds)) return null;
      if (++forcings >= 4) break;
      continue;
    }
    if (knownEmpty < 0) {
      grid[cell] = FILLED;
      if (!propagate(grid, w, h, rows, cols, seeds)) return null;
      if (++forcings >= 4) break;
      continue;
    }
    const worst = Math.min(knownFilled, knownEmpty);
    const total = knownFilled + knownEmpty;
    if (worst > bestWorst || (worst === bestWorst && total > bestTotal)) {
      bestCell = cell;
      bestWorst = worst;
      bestTotal = total;
      bestFirst = knownFilled >= knownEmpty ? FILLED : EMPTY;
    }
  }
  if (isSolved(grid)) return { cell: -1, tryFirst: FILLED };
  if (bestCell < 0) {
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return { cell: i, tryFirst: FILLED };
    }
    return { cell: -1, tryFirst: FILLED };
  }
  return { cell: bestCell, tryFirst: bestFirst };
}

// Pick the undecided line with the fewest consistent placements (rows
// first, then columns, lowest index wins ties). Counting placements for
// every undecided line each node is wasteful, so rank lines by unknown-cell
// count first (cheap) and count placements only for the few most
// constrained ones. This is a branching heuristic only; completeness does
// not depend on it. Returns null when every undecided line has fewer than
// 2 placements within the cap.
function pickBranchLine(grid, w, h, rows, cols) {
  const line = new Int8Array(Math.max(w, h));
  const ranked = [];
  const consider = (isRow, index, unknownCount) => {
    let at = ranked.length;
    for (let i = 0; i < ranked.length; i++) {
      if (unknownCount < ranked[i].unknownCount) { at = i; break; }
    }
    if (at < 8) {
      ranked.splice(at, 0, { isRow, index, unknownCount });
      if (ranked.length > 8) ranked.pop();
    }
  };
  for (let y = 0; y < h; y++) {
    let unknownCount = 0;
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === UNKNOWN) unknownCount++;
    }
    if (unknownCount > 0) consider(true, y, unknownCount);
  }
  for (let x = 0; x < w; x++) {
    let unknownCount = 0;
    for (let y = 0; y < h; y++) {
      if (grid[y * w + x] === UNKNOWN) unknownCount++;
    }
    if (unknownCount > 0) consider(false, x, unknownCount);
  }
  let best = null; // { isRow, index, count }
  for (const c of ranked) {
    if (c.isRow) {
      for (let x = 0; x < w; x++) line[x] = grid[c.index * w + x];
      const count = countPlacements(rows[c.index], line.subarray(0, w), PLACEMENT_CAP);
      if (count < 2) continue;
      if (best === null || count < best.count) {
        best = { isRow: true, index: c.index, count };
        if (count === 2) break;
      }
    } else {
      for (let y = 0; y < h; y++) line[y] = grid[y * w + c.index];
      const count = countPlacements(cols[c.index], line.subarray(0, h), PLACEMENT_CAP);
      if (count < 2) continue;
      if (best === null || count < best.count) {
        best = { isRow: false, index: c.index, count };
        if (count === 2) break;
      }
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Backtracking search. At each node propagate, then branch on the undecided
// line with the fewest consistent placements (>= 2): whole-line placements
// when there are few of them, otherwise a single unknown cell of that line
// (branching factor 2, propagation does the rest). The node budget is
// deterministic.
// ---------------------------------------------------------------------------
const searchState = { nodes: 0, budget: 0, over: false };

function search(grid, w, h, rows, cols, seeds) {
  if (!propagate(grid, w, h, rows, cols, seeds)) return null;
  if (isSolved(grid)) return grid;
  if (searchState.over) return null;
  if (searchState.nodes >= searchState.budget) {
    searchState.over = true;
    return null;
  }
  searchState.nodes++;

  const best = pickBranchLine(grid, w, h, rows, cols);

  // Whole-line branching only when the line has few placements: trying a
  // line with hundreds of placements fans the tree out hopelessly, so for
  // a many-placement line branch on one of its unknown cells instead
  // (branching factor 2, propagation does the rest).
  if (best !== null && best.count <= LINE_BRANCH_MAX) {
    const placements = best.isRow
      ? enumeratePlacements(rows[best.index], gridRow(grid, w, best.index), best.count + 1)
      : enumeratePlacements(cols[best.index], gridCol(grid, w, h, best.index), best.count + 1);
    if (placements !== null && placements.length >= 2) {
      for (const placement of placements) {
        const next = grid.slice();
        const seeds = [];
        const seen = new Uint8Array(w + h);
        if (best.isRow) {
          for (let x = 0; x < w; x++) {
            if (next[best.index * w + x] !== placement[x]) {
              next[best.index * w + x] = placement[x];
              const cv = h + x;
              if (!seen[cv]) { seen[cv] = 1; seeds.push(cv); }
            }
          }
        } else {
          for (let y = 0; y < h; y++) {
            if (next[y * w + best.index] !== placement[y]) {
              next[y * w + best.index] = placement[y];
              if (!seen[y]) { seen[y] = 1; seeds.push(y); }
            }
          }
        }
        const solved = search(next, w, h, rows, cols, seeds);
        if (solved !== null) return solved;
        if (searchState.over) return null;
      }
      return null;
    }
  }

  // Single-cell branching on the highest-cascade cell (see
  // chooseBranchCell): it also probes, so a contradiction here means this
  // node is dead, and a solved grid means probing finished the puzzle.
  const pick = chooseBranchCell(grid, w, h, rows, cols, best);
  if (pick === null) return null;
  if (pick.cell < 0) return grid;
  const cell = pick.cell;
  const cy = Math.floor(cell / w);
  const cx = cell % w;
  const order = pick.tryFirst === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const value of order) {
    const next = grid.slice();
    next[cell] = value;
    const solved = search(next, w, h, rows, cols, [cy, h + cx]);
    if (solved !== null) return solved;
    if (searchState.over) return null;
  }
  return null;
}

// Scratch-free row/column views (fresh arrays, used once per branch pick).
function gridRow(grid, w, y) {
  const out = new Int8Array(w);
  for (let x = 0; x < w; x++) out[x] = grid[y * w + x];
  return out;
}
function gridCol(grid, w, h, x) {
  const out = new Int8Array(h);
  for (let y = 0; y < h; y++) out[y] = grid[y * w + x];
  return out;
}

function solvePuzzle(puzzle) {
  const { w, h, rows, cols } = puzzle;
  const grid = new Int8Array(w * h).fill(UNKNOWN);
  searchState.nodes = 0;
  searchState.over = false;
  searchState.budget = Math.min(
    NODE_BUDGET_PER_PUZZLE,
    Math.max(0, NODE_BUDGET_TOTAL - solvePuzzle.totalNodes),
  );
  const solved = search(grid, w, h, rows, cols, null);
  solvePuzzle.totalNodes += searchState.nodes;
  // On success the solved grid is returned; otherwise the propagated partial
  // grid (unknowns written '.' by gridText) keeps the answer in format.
  return solved !== null ? solved : grid;
}
solvePuzzle.totalNodes = 0;

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    let text;
    try {
      text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    } catch {
      continue;
    }
    let puzzle;
    try {
      puzzle = parsePuzzle(text);
    } catch {
      continue;
    }
    let out;
    try {
      out = gridText(solvePuzzle(puzzle), puzzle.w, puzzle.h);
    } catch {
      out = gridText(new Int8Array(puzzle.w * puzzle.h).fill(UNKNOWN), puzzle.w, puzzle.h);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), out);
  }
}

main();

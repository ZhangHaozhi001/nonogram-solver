// Nonogram solver: line DP propagation + probing + DFS backtracking.
// Pure JS (erasable TS), Node builtins only, fully deterministic:
// budgets are counted in work units (line solves), never wall clock.
const fs = require('node:fs');
const path = require('node:path');

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';

// ---- puzzle parsing ----
function parsePuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const W = dims[0], H = dims[1];
  const rowClues = [], colClues = [];
  for (let r = 0; r < H; r++) {
    const t = (lines[1 + r] || '0').trim();
    rowClues.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < W; c++) {
    const t = (lines[1 + H + c] || '0').trim();
    colClues.push(t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  return { W, H, rowClues, colClues };
}

// ---- line solver: DP intersection ----
// known: Int8Array length n, 0 unknown, 1 black, 2 white.
// Returns Int8Array forced (0 unknown, 1 black, 2 white) or null if infeasible.
function solveLine(clue, known, n) {
  const m = clue.length;
  // whitePref[i] = #known-white cells in known[0..i): O(1) block-white test.
  const whitePref = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) whitePref[i + 1] = whitePref[i] + (known[i] === 2 ? 1 : 0);
  const blockWhiteFree = (s, e) => whitePref[e] - whitePref[s] === 0;
  // pref[i][j]: cells [0..i) filled with first j blocks (no condition on cell i-1).
  const pref = new Uint8Array((n + 1) * (m + 1));
  const suf = new Uint8Array((n + 1) * (m + 1));
  const at = (a, i, j) => a[i * (m + 1) + j];
  const set = (a, i, j, v) => { a[i * (m + 1) + j] = v; };
  set(pref, 0, 0, 1);
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= m; j++) {
      let ok = 0;
      if (known[i - 1] !== 1 && at(pref, i - 1, j)) ok = 1;
      if (!ok && j > 0) {
        const b = clue[j - 1], s = i - b;
        if (s >= 0 && blockWhiteFree(s, i) && (s === 0 ? j === 1 : (known[s - 1] !== 1 && at(pref, s - 1, j - 1)))) ok = 1;
      }
      set(pref, i, j, ok);
    }
  }
  if (!at(pref, n, m)) return null;
  set(suf, n, m, 1);
  for (let i = n - 1; i >= 0; i--) {
    for (let j = 0; j <= m; j++) {
      let ok = 0;
      if (known[i] !== 1 && at(suf, i + 1, j)) ok = 1;
      if (!ok && j < m) {
        const b = clue[j], e = i + b;
        if (e <= n && blockWhiteFree(i, e)) {
          if (e === n) ok = (j + 1 === m) ? 1 : 0;
          else if (known[e] !== 1 && at(suf, e + 1, j + 1)) ok = 1;
        }
      }
      set(suf, i, j, ok);
    }
  }
  const forced = new Int8Array(n);
  const canB = new Uint8Array(n);
  // black possible: per (block, start) placement feasible, mark range via diff array.
  const diff = new Int16Array(n + 1);
  for (let j = 0; j < m; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!blockWhiteFree(s, s + b)) continue;
      if (!(s === 0 ? j === 0 : (known[s - 1] !== 1 && at(pref, s - 1, j)))) continue;
      const e = s + b;
      if (e === n) { if (j + 1 !== m) continue; }
      else if (!(known[e] !== 1 && at(suf, e + 1, j + 1))) continue;
      diff[s]++; diff[e]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    canB[p] = run > 0 ? 1 : 0;
  }
  for (let p = 0; p < n; p++) {
    let canW = 0;
    for (let j = 0; j <= m; j++) {
      if (at(pref, p, j) && at(suf, p + 1, j)) { canW = 1; break; }
    }
    if (canB[p] && !canW) forced[p] = 1;
    else if (canW && !canB[p]) forced[p] = 2;
    else forced[p] = 0;
  }
  return forced;
}

// Placement-count DP: frac[p] = fraction of feasible placements with cell p black.
// Counts are doubles (exact enough for n<=70; totals stay far below 1e308).
function lineFractions(clue, known, n) {
  const m = clue.length;
  const whitePref = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) whitePref[i + 1] = whitePref[i] + (known[i] === 2 ? 1 : 0);
  const free = (s, e) => whitePref[e] - whitePref[s] === 0;
  const P = new Float64Array((n + 1) * (m + 1));
  const S = new Float64Array((n + 1) * (m + 1));
  const at = (a, i, j) => a[i * (m + 1) + j];
  const set = (a, i, j, v) => { a[i * (m + 1) + j] = v; };
  set(P, 0, 0, 1);
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (known[i - 1] !== 1) v += at(P, i - 1, j);
      if (j > 0) {
        const b = clue[j - 1], s = i - b;
        if (s >= 0 && free(s, i)) v += s === 0 ? (j === 1 ? 1 : 0) : (known[s - 1] !== 1 ? at(P, s - 1, j - 1) : 0);
      }
      set(P, i, j, v);
    }
  }
  const total = at(P, n, m);
  if (total === 0) return null;
  set(S, n, m, 1);
  for (let i = n - 1; i >= 0; i--) {
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (known[i] !== 1) v += at(S, i + 1, j);
      if (j < m) {
        const b = clue[j], e = i + b;
        if (e <= n && free(i, e)) {
          if (e === n) v += (j + 1 === m) ? 1 : 0;
          else if (known[e] !== 1) v += at(S, e + 1, j + 1);
        }
      }
      set(S, i, j, v);
    }
  }
  const frac = new Float64Array(n);
  for (let j = 0; j < m; j++) {
    const b = clue[j];
    for (let s = 0; s + b <= n; s++) {
      if (!free(s, s + b)) continue;
      const pre = s === 0 ? (j === 0 ? 1 : 0) : (known[s - 1] !== 1 ? at(P, s - 1, j) : 0);
      if (pre === 0) continue;
      const e = s + b;
      const suf = e === n ? (j + 1 === m ? 1 : 0) : (known[e] !== 1 ? at(S, e + 1, j + 1) : 0);
      if (suf === 0) continue;
      const w = pre * suf;
      for (let k = s; k < e; k++) frac[k] += w;
    }
  }
  for (let p = 0; p < n; p++) frac[p] /= total;
  return frac;
}

// ---- solver state ----
class Solver {
  constructor(puz, budget) {
    this.W = puz.W; this.H = puz.H;
    this.rowClues = puz.rowClues; this.colClues = puz.colClues;
    this.grid = new Int8Array(puz.W * puz.H); // 0 unknown, 1 black, 2 white
    this.budget = budget;
    this.spent = 0;
    this.nodes = 0;
    this.big = puz.W * puz.H > 2500;
  }
  // propagate from a queue of line ids (0..H-1 rows, H..H+W-1 cols).
  // grid is mutated. Returns false on contradiction, 'budget' on exhaustion.
  propagate(grid, queue) {
    const { W, H } = this;
    const inQ = new Uint8Array(H + W);
    const q = queue.slice();
    for (const id of q) inQ[id] = 1;
    let head = 0;
    const known = new Int8Array(Math.max(W, H));
    while (head < q.length) {
      const id = q[head++];
      inQ[id] = 0;
      if (this.spent >= this.budget) return 'budget';
      const isRow = id < H;
      const clue = isRow ? this.rowClues[id] : this.colClues[id - H];
      const n = isRow ? W : H;
      if (isRow) { for (let i = 0; i < W; i++) known[i] = grid[id * W + i]; }
      else { const c = id - H; for (let i = 0; i < H; i++) known[i] = grid[i * W + c]; }
      this.spent++;
      const forced = solveLine(clue, known, n);
      if (forced === null) return false;
      for (let i = 0; i < n; i++) {
        if (forced[i] === 0) continue;
        const idx = isRow ? id * W + i : i * W + (id - H);
        if (grid[idx] === 0) {
          grid[idx] = forced[i];
          const cross = isRow ? H + i : i;
          if (!inQ[cross]) { inQ[cross] = 1; q.push(cross); }
        } else if (grid[idx] !== forced[i]) return false;
      }
    }
    return true;
  }
  allLines() {
    const q = [];
    for (let i = 0; i < this.H + this.W; i++) q.push(i);
    return q;
  }
  unknownCount(grid) {
    let c = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === 0) c++;
    return c;
  }
  // Trial: set cell idx to val, propagate a clone. Returns 'ok' | 'contra' | 'budget'.
  trial(grid, idx, val) {
    const g = grid.slice();
    g[idx] = val;
    const r = this.propagate(g, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
    if (r === false) return 'contra';
    if (r === 'budget') return 'budget';
    return { grid: g };
  }
  // Full probing pass over unknown cells (fixed order). Mutates grid.
  // Returns false (contradiction), 'budget', or number of cells fixed.
  probe(grid) {
    let fixed = 0;
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== 0) continue;
      if (this.spent >= this.budget) return 'budget';
      const tb = this.trial(grid, idx, 1);
      if (tb === 'budget') return 'budget';
      if (tb === 'contra') {
        grid[idx] = 2;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        fixed++;
        continue;
      }
      const tw = this.trial(grid, idx, 2);
      if (tw === 'budget') return 'budget';
      if (tw === 'contra') {
        grid[idx] = 1;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        fixed++;
      }
    }
    return fixed;
  }
  // Pick a branching cell: unknown cell on the line with fewest unknowns.
  pickBranch(grid) {
    const { W, H } = this;
    let bestLine = -1, bestUnk = Infinity, bestIsRow = true;
    for (let r = 0; r < H; r++) {
      let u = 0;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u < bestUnk) { bestUnk = u; bestLine = r; bestIsRow = true; }
    }
    for (let c = 0; c < W; c++) {
      let u = 0;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u < bestUnk) { bestUnk = u; bestLine = c; bestIsRow = false; }
    }
    if (bestLine < 0) return -1;
    if (bestIsRow) {
      for (let c = 0; c < W; c++) if (grid[bestLine * W + c] === 0) return bestLine * W + c;
    } else {
      for (let r = 0; r < H; r++) if (grid[r * W + bestLine] === 0) return r * W + bestLine;
    }
    return -1;
  }
  // Targeted probing: probe only unknown cells on lines with few unknowns
  // (cheap early, powerful once the grid is partly determined).
  // Returns false (contradiction), 'budget', or number of cells fixed.
  probeTargeted(grid, maxUnk) {
    const { W, H } = this;
    let fixed = 0;
    const cells = [];
    for (let r = 0; r < H; r++) {
      let u = 0;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u <= maxUnk) for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) cells.push(r * W + c);
    }
    for (let c = 0; c < W; c++) {
      let u = 0;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u <= maxUnk) for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) cells.push(r * W + c);
    }
    cells.sort((a, b) => a - b);
    const seen = new Set();
    for (const idx of cells) {
      if (seen.has(idx) || grid[idx] !== 0) continue;
      seen.add(idx);
      if (this.spent >= this.budget) return 'budget';
      const tb = this.trial(grid, idx, 1);
      if (tb === 'budget') return 'budget';
      if (tb === 'contra') {
        grid[idx] = 2;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        fixed++;
        continue;
      }
      const tw = this.trial(grid, idx, 2);
      if (tw === 'budget') return 'budget';
      if (tw === 'contra') {
        grid[idx] = 1;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        fixed++;
      }
    }
    return fixed;
  }
  // DFS with probing only at the root; deeper nodes use strong branching:
  // trial both values on a few candidate cells, branch on the most
  // constraining one (contradiction in a trial fixes the opposite value).
  dfs(grid, depth) {
    if (this.spent >= this.budget) return 'budget';
    if (this.unknownCount(grid) === 0) return true;
    this.nodes++;
    // Targeted probing at every node (cheap when lines are unconstrained).
    for (let pass = 0; pass < 3; pass++) {
      const r = this.probeTargeted(grid, 20);
      if (r === false) return false;
      if (r === 'budget') return 'budget';
      if (r === 0) break;
      const p = this.propagate(grid, this.allLines());
      if (p === false) return false;
      if (p === 'budget') return 'budget';
      if (this.unknownCount(grid) === 0) return true;
    }
    // Candidate cells: first unknown cell of each of the most constrained lines.
    const cands = this.pickCandidates(grid, 8);
    let bestIdx = -1, bestMin = -1, bestFirst = 1;
    for (const idx of cands) {
      if (this.spent >= this.budget) return 'budget';
      const before = this.unknownCount(grid);
      const tb = this.trial(grid, idx, 1);
      if (tb === 'budget') return 'budget';
      if (tb === 'contra') {
        grid[idx] = 2;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        return this.dfs(grid, depth);
      }
      const gainB = before - this.unknownCount(tb.grid);
      const tw = this.trial(grid, idx, 2);
      if (tw === 'budget') return 'budget';
      if (tw === 'contra') {
        grid[idx] = 1;
        const r = this.propagate(grid, [Math.floor(idx / this.W), this.H + (idx % this.W)]);
        if (r === false) return false;
        if (r === 'budget') return 'budget';
        return this.dfs(grid, depth);
      }
      const gainW = before - this.unknownCount(tw.grid);
      const mn = gainB < gainW ? gainB : gainW;
      if (mn > bestMin) { bestMin = mn; bestIdx = idx; bestFirst = gainB >= gainW ? 1 : 2; }
    }
    if (bestIdx < 0) bestIdx = this.pickBranch(grid);
    if (bestIdx < 0) return true;
    const order = bestFirst === 1 ? [1, 2] : [2, 1];
    for (const val of order) {
      if (this.spent >= this.budget) return 'budget';
      const g = grid.slice();
      g[bestIdx] = val;
      const r = this.propagate(g, [Math.floor(bestIdx / this.W), this.H + (bestIdx % this.W)]);
      if (r === false || r === 'budget') {
        if (r === 'budget') return 'budget';
        continue;
      }
      const d = this.dfs(g, depth + 1);
      if (d === true) { grid.set(g); return true; }
      if (d === 'budget') return 'budget';
    }
    return false;
  }
  // Fraction-guided branch: cell with black-fraction furthest from 0.5 on the
  // most constrained line; try the majority value first.
  pickBranchFrac(grid) {
    const { W, H } = this;
    let bestLine = -1, bestUnk = Infinity, bestIsRow = true;
    for (let r = 0; r < H; r++) {
      let u = 0;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u < bestUnk) { bestUnk = u; bestLine = r; bestIsRow = true; }
    }
    for (let c = 0; c < W; c++) {
      let u = 0;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) u++;
      if (u > 0 && u < bestUnk) { bestUnk = u; bestLine = c; bestIsRow = false; }
    }
    if (bestLine < 0) return null;
    const clue = bestIsRow ? this.rowClues[bestLine] : this.colClues[bestLine];
    const n = bestIsRow ? W : H;
    const known = new Int8Array(n);
    if (bestIsRow) { for (let i = 0; i < W; i++) known[i] = grid[bestLine * W + i]; }
    else { for (let i = 0; i < H; i++) known[i] = grid[i * W + bestLine]; }
    const frac = lineFractions(clue, known, n);
    let bestIdx = -1, bestSkew = -1, bestFirst = 1;
    for (let i = 0; i < n; i++) {
      if (known[i] !== 0) continue;
      const f = frac ? frac[i] : 0.5;
      const skew = f >= 0.5 ? f : 1 - f;
      if (skew > bestSkew) {
        bestSkew = skew;
        bestIdx = bestIsRow ? bestLine * W + i : i * W + bestLine;
        bestFirst = f >= 0.5 ? 1 : 2;
      }
    }
    if (bestIdx < 0) return null;
    return { idx: bestIdx, first: bestFirst };
  }
  // DFS with fraction-guided branching (cheap per node) + targeted probing.
  dfsFrac(grid, depth) {
    if (this.spent >= this.budget) return 'budget';
    if (this.unknownCount(grid) === 0) return true;
    this.nodes++;
    for (let pass = 0; pass < 3; pass++) {
      const r = this.probeTargeted(grid, 20);
      if (r === false) return false;
      if (r === 'budget') return 'budget';
      if (r === 0) break;
      const p = this.propagate(grid, this.allLines());
      if (p === false) return false;
      if (p === 'budget') return 'budget';
      if (this.unknownCount(grid) === 0) return true;
    }
    const pick = this.pickBranchFrac(grid);
    if (!pick) return true;
    const order = pick.first === 1 ? [1, 2] : [2, 1];
    for (const val of order) {
      if (this.spent >= this.budget) return 'budget';
      const g = grid.slice();
      g[pick.idx] = val;
      const r = this.propagate(g, [Math.floor(pick.idx / this.W), this.H + (pick.idx % this.W)]);
      if (r === false || r === 'budget') {
        if (r === 'budget') return 'budget';
        continue;
      }
      const d = this.dfsFrac(g, depth + 1);
      if (d === true) { grid.set(g); return true; }
      if (d === 'budget') return 'budget';
    }
    return false;
  }
  // First unknown cell of each of the `k` lines with fewest unknowns.
  pickCandidates(grid, k) {
    const { W, H } = this;
    const lines = [];
    for (let r = 0; r < H; r++) {
      let u = 0, first = -1;
      for (let c = 0; c < W; c++) if (grid[r * W + c] === 0) { if (first < 0) first = r * W + c; u++; }
      if (u > 0) lines.push([u, first]);
    }
    for (let c = 0; c < W; c++) {
      let u = 0, first = -1;
      for (let r = 0; r < H; r++) if (grid[r * W + c] === 0) { if (first < 0) first = r * W + c; u++; }
      if (u > 0) lines.push([u, first]);
    }
    lines.sort((a, b) => a[0] - b[0]);
    const out = [], seen = new Set();
    for (const [, idx] of lines) {
      if (seen.has(idx)) continue;
      seen.add(idx);
      out.push(idx);
      if (out.length >= k) break;
    }
    return out;
  }
  solve() {
    const r = this.propagate(this.grid, this.allLines());
    if (r === false) return { ok: false, grid: this.grid };
    if (r === 'budget') return { ok: false, grid: this.grid, budget: true };
    let d;
    // Root probing, then size-dependent DFS: strong branching for small/medium
    // puzzles, fraction-guided branching for the big tier.
    // Big puzzles: probing barely fixes anything, so spend only 1 pass on it.
    const probePasses = this.big ? 1 : 3;
    for (let pass = 0; pass < probePasses; pass++) {
      const pr = this.probe(this.grid);
      if (pr === false) return { ok: false, grid: this.grid };
      if (pr === 'budget') return { ok: false, grid: this.grid, budget: true };
      if (pr === 0) break;
      const p = this.propagate(this.grid, this.allLines());
      if (p === false) return { ok: false, grid: this.grid };
      if (p === 'budget') return { ok: false, grid: this.grid, budget: true };
    }
    d = this.big ? this.dfsFrac(this.grid, 0) : this.dfs(this.grid, 0);
    if (d === true) return { ok: true, grid: this.grid };
    return { ok: false, grid: this.grid, budget: d === 'budget' };
  }
}

function verify(puz, grid) {
  const { W, H } = puz;
  const lineOk = (clue, cells) => {
    const runs = [];
    let cur = 0;
    for (const v of cells) {
      if (v === 1) cur++;
      else if (cur > 0) { runs.push(cur); cur = 0; }
    }
    if (cur > 0) runs.push(cur);
    if (runs.length !== clue.length) return false;
    for (let i = 0; i < runs.length; i++) if (runs[i] !== clue[i]) return false;
    return true;
  };
  for (let r = 0; r < H; r++) {
    const cells = [];
    for (let c = 0; c < W; c++) cells.push(grid[r * W + c]);
    if (!lineOk(puz.rowClues[r], cells)) return false;
  }
  for (let c = 0; c < W; c++) {
    const cells = [];
    for (let r = 0; r < H; r++) cells.push(grid[r * W + c]);
    if (!lineOk(puz.colClues[c], cells)) return false;
  }
  return true;
}

function gridToText(puz, grid) {
  const rows = [];
  for (let r = 0; r < puz.H; r++) {
    let s = '';
    for (let c = 0; c < puz.W; c++) s += grid[r * puz.W + c] === 1 ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function main() {
  const ids = fs.readdirSync(INPUT_DIR).filter((d) => /^i\d+$/.test(d)).sort();
  const puzzles = [];
  for (const id of ids) {
    const p = path.join(INPUT_DIR, id, 'puzzle.txt');
    if (!fs.existsSync(p)) continue;
    puzzles.push({ id, puz: parsePuzzle(fs.readFileSync(p, 'utf8')) });
  }
  // Smallest first: lock in easy points, keep big puzzles from eating the pool.
  puzzles.sort((a, b) => (a.puz.W * a.puz.H) - (b.puz.W * b.puz.H));
  for (const { id, puz } of puzzles) {
    const cells = puz.W * puz.H;
    const budget = cells <= 700 ? 60000 : cells <= 1500 ? 250000 : cells <= 2500 ? 400000 : 70000;
    const solver = new Solver(puz, budget);
    const res = solver.solve();
    let ok = res.ok && verify(puz, res.grid);
    const outDir = path.join(OUTPUT_DIR, id);
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, 'solution.txt'), gridToText(puz, res.grid));
  }
}

main();

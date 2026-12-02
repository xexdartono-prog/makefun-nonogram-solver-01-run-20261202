// Nonogram solver: exact line solving by block-placement DP, probing, and
// completion branching. Deterministic: work is budgeted by counters,
// never by the clock, so two runs write the same bytes.
import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.argv[2] || process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.argv[3] || process.env.MAKEFUN_OUTPUT_DIR || '/output';
const UNKNOWN = 0, FILLED = 1, EMPTY = 2;

// ---------- line solving by block-placement DP ----------
// For a line with clue c[0..m-1] and known cells vals[0..n-1]:
//   place[k][s]: block k may start at s (no EMPTY inside, boundary cells
//     not FILLED).
//   F[k][i]: blocks 0..k-1 placed in [0,i), every FILLED cell there
//     covered, and cell i-1 empty (or i == 0).
//   B[k][i]: blocks k..m-1 placed in [i,n), every FILLED cell there
//     covered, and cell i empty (or i == n).
// Cell i can be FILLED iff some feasible placement covers it; it can be
// EMPTY iff F[k][i] and B[k][i+1] hold for some k.
function buildLine(clue) {
  return { clue, m: clue.length, cache: new Map() };
}

const scratchF = new Int32Array(256);
const scratchE = new Int32Array(256);
const scratchFB = new Uint8Array(256 * 256);
const scratchBB = new Uint8Array(256 * 256);

function lineSolve(L, vals, n, canF, canE) {
  const { clue, m } = L;
  // prefix counts
  const fPre = scratchF;
  const ePre = scratchE;
  for (let i = 0; i < n; i++) {
    fPre[i + 1] = fPre[i] + (vals[i] === FILLED ? 1 : 0);
    ePre[i + 1] = ePre[i] + (vals[i] === EMPTY ? 1 : 0);
  }
  const canPlace = (k, s) => {
    const len = clue[k];
    if (s < 0 || s + len > n) return false;
    if (ePre[s + len] - ePre[s] > 0) return false;
    if (s > 0 && vals[s - 1] === FILLED) return false;
    if (s + len < n && vals[s + len] === FILLED) return false;
    return true;
  };
  const stride = n + 1;
  const F = scratchFB;
  const B = scratchBB;
  F.fill(0, 0, (m + 1) * stride);
  B.fill(0, 0, (m + 1) * stride);
  for (let i = 0; i <= n; i++) F[i] = fPre[i] === 0 ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const len = clue[k - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (vals[i - 1] !== FILLED && F[k * stride + i - 1]) v = 1;
      const s = i - 1 - len;
      if (!v && s >= 0 && F[(k - 1) * stride + s] && canPlace(k - 1, s)) v = 1;
      F[k * stride + i] = v;
    }
  }
  // B[k][i]: blocks k..m-1 placed in [i,n), every FILLED cell there
  // covered, and cell i-1 is a separator (or i == 0).
  for (let i = 0; i <= n; i++) B[m * stride + i] = fPre[n] - fPre[i] === 0 ? 1 : 0;
  for (let k = m - 1; k >= 0; k--) {
    const len = clue[k];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (vals[i] !== FILLED && B[k * stride + i + 1]) v = 1;
      if (!v && canPlace(k, i)) {
        v = i + len < n ? B[(k + 1) * stride + i + len + 1] : (k + 1 === m ? 1 : 0);
      }
      B[k * stride + i] = v;
    }
  }
  if (!B[0]) return false;
  canF.fill(0, 0, n);
  canE.fill(0, 0, n);
  for (let k = 0; k < m; k++) {
    const len = clue[k];
    for (let s = 0; s + len <= n; s++) {
      if (!canPlace(k, s)) continue;
      if (!F[k * stride + s]) continue;
      const rest = s + len < n ? B[(k + 1) * stride + s + len + 1] : (k + 1 === m ? 1 : 0);
      if (!rest) continue;
      for (let i = s; i < s + len; i++) canF[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    if (vals[i] === FILLED) continue;
    for (let k = 0; k <= m; k++) {
      if (F[k * stride + i + 1] && B[k * stride + i + 1]) { canE[i] = 1; break; }
    }
  }
  for (let i = 0; i < n; i++) if (!canF[i] && !canE[i]) return false;
  return true;
}

// Count completions from block k with earliest start pos (cell pos-1 is a
// separator), capped. Memoised per call.
function countCompletions(L, vals, n, cap) {
  const { clue, m } = L;
  const fPre = new Int32Array(n + 1);
  const ePre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    fPre[i + 1] = fPre[i] + (vals[i] === FILLED ? 1 : 0);
    ePre[i + 1] = ePre[i] + (vals[i] === EMPTY ? 1 : 0);
  }
  const canPlace = (k, s) => {
    const len = clue[k];
    if (s + len > n) return false;
    if (ePre[s + len] - ePre[s] > 0) return false;
    if (s > 0 && vals[s - 1] === FILLED) return false;
    if (s + len < n && vals[s + len] === FILLED) return false;
    return true;
  };
  const memo = new Map();
  function rec(k, pos) {
    if (k === m) return fPre[n] - fPre[pos] === 0 ? 1 : 0;
    const key = k * (n + 2) + pos;
    if (memo.has(key)) return memo.get(key);
    let total = 0;
    const len = clue[k];
    for (let s = pos; s + len <= n; s++) {
      if (s > pos && vals[s - 1] === FILLED) break;
      if (fPre[s] - fPre[pos] > 0) break;
      if (!canPlace(k, s)) continue;
      total += rec(k + 1, Math.min(n, s + len + 1));
      if (total >= cap) { total = cap; break; }
    }
    memo.set(key, total);
    return total;
  }
  return rec(0, 0);
}

// Enumerate up to cap completions by placing blocks left to right.
function enumerateCompletions(L, vals, n, cap) {
  const { clue, m } = L;
  const fPre = new Int32Array(n + 1);
  const ePre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    fPre[i + 1] = fPre[i] + (vals[i] === FILLED ? 1 : 0);
    ePre[i + 1] = ePre[i] + (vals[i] === EMPTY ? 1 : 0);
  }
  const canPlace = (k, s) => {
    const len = clue[k];
    if (s + len > n) return false;
    if (ePre[s + len] - ePre[s] > 0) return false;
    if (s > 0 && vals[s - 1] === FILLED) return false;
    if (s + len < n && vals[s + len] === FILLED) return false;
    return true;
  };
  const out = [];
  const cur = new Int8Array(n).fill(EMPTY);
  function rec(k, pos) {
    if (out.length >= cap) return;
    if (k === m) {
      if (fPre[n] - fPre[pos] === 0) out.push(Int8Array.from(cur));
      return;
    }
    const len = clue[k];
    for (let s = pos; s + len <= n; s++) {
      if (fPre[s] - fPre[pos] > 0) break;
      if (!canPlace(k, s)) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(k + 1, Math.min(n, s + len + 1));
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
  return out;
}

// ---------- puzzle solver ----------
class BudgetError extends Error {}

function solvePuzzle(W, H, rowClues, colClues) {
  const grid = new Int8Array(W * H);
  const lines = [];
  for (let r = 0; r < H; r++) lines.push({ L: buildLine(rowClues[r]), n: W, row: r, col: -1 });
  for (let c = 0; c < W; c++) lines.push({ L: buildLine(colClues[c]), n: H, row: -1, col: c });
  const NL = lines.length;
  const maxN = Math.max(W, H);
  const vals = new Int8Array(maxN);
  const canF = new Uint8Array(maxN);
  const canE = new Uint8Array(maxN);
  const trail = [];
  const inQueue = new Uint8Array(NL);
  let queue = [];
  let lineSolves = 0;
  let nodes = 0;
  let exhausted = false;
  const solveBudget = W * H <= 2600 ? 2500000 : 600000;
  const nodeBudget = 2000000;

  const cellIndex = (ln, i) => (ln.row >= 0 ? ln.row * W + i : i * W + ln.col);

  function enqueue(li) {
    if (!inQueue[li]) { inQueue[li] = 1; queue.push(li); }
  }
  function enqueueAll() { for (let li = 0; li < NL; li++) enqueue(li); }

  function setCell(idx, v) {
    const cur = grid[idx];
    if (cur === v) return true;
    if (cur !== UNKNOWN) return false;
    grid[idx] = v;
    trail.push(idx);
    enqueue(Math.floor(idx / W));
    enqueue(H + (idx % W));
    return true;
  }

  function extract(ln) {
    for (let i = 0; i < ln.n; i++) vals[i] = grid[cellIndex(ln, i)];
  }

  function solveLineCached(ln) {
    let key = '';
    for (let i = 0; i < ln.n; i++) key += vals[i];
    const hit = ln.L.cache.get(key);
    if (hit) {
      canF.set(hit.f);
      canE.set(hit.e);
      return hit.ok;
    }
    const ok = lineSolve(ln.L, vals, ln.n, canF, canE);
    if (ln.L.cache.size < 4000) {
      ln.L.cache.set(key, { ok, f: Uint8Array.from(canF.subarray(0, ln.n)), e: Uint8Array.from(canE.subarray(0, ln.n)) });
    }
    return ok;
  }

  function propagate() {
    while (queue.length > 0) {
      const li = queue.pop();
      inQueue[li] = 0;
      const ln = lines[li];
      extract(ln);
      lineSolves++;
      if (lineSolves > solveBudget) throw new BudgetError();
      if (!solveLineCached(ln)) return false;
      for (let i = 0; i < ln.n; i++) {
        if (vals[i] !== UNKNOWN) continue;
        if (canF[i] && !canE[i]) { if (!setCell(cellIndex(ln, i), FILLED)) return false; }
        else if (canE[i] && !canF[i]) { if (!setCell(cellIndex(ln, i), EMPTY)) return false; }
      }
    }
    return true;
  }

  function undo(checkpoint) {
    while (trail.length > checkpoint) grid[trail.pop()] = UNKNOWN;
    queue = [];
    inQueue.fill(0);
  }

  function unknownCount() {
    let u = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
    return u;
  }

  function lineUnknowns(li) {
    const ln = lines[li];
    let u = 0;
    for (let i = 0; i < ln.n; i++) if (grid[cellIndex(ln, i)] === UNKNOWN) u++;
    return u;
  }

  // Probe one cell: test both values with propagation only. Returns
  // {contra} or {changed, impact} after applying forced survivors and
  // cells forced under both values.
  function probeCell(idx) {
    const cp = trail.length;
    setCell(idx, FILLED);
    let okF = false;
    try { okF = propagate(); } catch (e) { undo(cp); throw e; }
    const forcedF = new Map();
    if (okF) for (let t = cp; t < trail.length; t++) forcedF.set(trail[t], grid[trail[t]]);
    undo(cp);
    setCell(idx, EMPTY);
    let okE = false;
    try { okE = propagate(); } catch (e) { undo(cp); throw e; }
    const forcedE = new Map();
    if (okE) for (let t = cp; t < trail.length; t++) forcedE.set(trail[t], grid[trail[t]]);
    undo(cp);
    if (!okF && !okE) return { contra: true, changed: false, impact: 0, fSize: 0, eSize: 0 };
    if (!okF) { setCell(idx, EMPTY); if (!propagate()) return { contra: true, changed: false, impact: 0, fSize: 0, eSize: 0 }; return { contra: false, changed: true, impact: forcedE.size, fSize: 0, eSize: forcedE.size }; }
    if (!okE) { setCell(idx, FILLED); if (!propagate()) return { contra: true, changed: false, impact: 0, fSize: 0, eSize: 0 }; return { contra: false, changed: true, impact: forcedF.size, fSize: forcedF.size, eSize: 0 }; }
    let applied = false;
    for (const [cIdx, v] of forcedF) {
      if (forcedE.get(cIdx) === v && grid[cIdx] === UNKNOWN) { setCell(cIdx, v); applied = true; }
    }
    if (applied && !propagate()) return { contra: true, changed: false, impact: 0, fSize: 0, eSize: 0 };
    return { contra: false, changed: applied, impact: Math.min(forcedF.size, forcedE.size), fSize: forcedF.size, eSize: forcedE.size };
  }

  // Probing round over cells whose row+column unknowns fit the cap.
  // Returns 'contra' on contradiction, true when something changed.
  function probeRound(maxCombined) {
    let changed = false;
    const order = [];
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNKNOWN) continue;
      const r = Math.floor(idx / W), c = idx % W;
      const combined = lineUnknowns(r) + lineUnknowns(H + c);
      if (combined <= maxCombined) order.push({ idx, combined });
    }
    order.sort((a, b) => a.combined - b.combined || a.idx - b.idx);
    for (const { idx } of order) {
      if (grid[idx] !== UNKNOWN) continue;
      const res = probeCell(idx);
      if (res.contra) return 'contra';
      if (res.changed) changed = true;
    }
    return changed;
  }

  // Probability that a cell is FILLED, from its perpendicular line's
  // completion counts. Used only to order branches.
  function filledProb(idx, branchRow) {
    const r = Math.floor(idx / W), c = idx % W;
    const ln = branchRow ? lines[H + c] : lines[r];
    extract(ln);
    const total = countCompletions(ln.L, vals, ln.n, 100000);
    if (total === 0) return 0.5;
    const pos = branchRow ? r : c;
    const saved = vals[pos];
    vals[pos] = FILLED;
    const filled = countCompletions(ln.L, vals, ln.n, 100000);
    vals[pos] = saved;
    return filled / total;
  }

  function pickBranchLine() {
    const cand = [];
    for (let li = 0; li < NL; li++) {
      const u = lineUnknowns(li);
      if (u > 0) cand.push({ li, u });
    }
    if (cand.length === 0) return null;
    cand.sort((a, b) => a.u - b.u || a.li - b.li);
    let best = null;
    const probe = Math.min(cand.length, 6);
    for (let k = 0; k < probe; k++) {
      const ln = lines[cand[k].li];
      extract(ln);
      const cnt = countCompletions(ln.L, vals, ln.n, 300);
      if (cnt === 0) return { li: cand[k].li, count: 0 };
      if (!best || cnt < best.count) best = { li: cand[k].li, count: cnt };
      if (best.count === 2) break;
    }
    return best;
  }

  // Seeded PRNG (mulberry32) for restart randomisation; the seed comes
  // from the puzzle itself, so runs stay deterministic.
  let rngState = 0;
  function rand() {
    rngState |= 0; rngState = (rngState + 0x6D2B79F5) | 0;
    let t = Math.imul(rngState ^ (rngState >>> 15), 1 | rngState);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  let restartNodes = 0;
  let restartCap = 0;

  let beliefs = null;
  function search(depth) {
    if (unknownCount() === 0) return true;
    nodes++;
    restartNodes++;
    if (nodes > nodeBudget || restartNodes > restartCap) { exhausted = true; return false; }
    // Probe the most constrained line's cells before branching.
    for (let iter = 0; iter < 2; iter++) {
      const probePick = pickBranchLine();
      if (!probePick || probePick.count === 0) return false;
      const pln = lines[probePick.li];
      let changed = false;
      for (let i = 0; i < pln.n; i++) {
        const idx = cellIndex(pln, i);
        if (grid[idx] !== UNKNOWN) continue;
        const res = probeCell(idx);
        if (res.contra) return false;
        if (res.changed) changed = true;
        if (unknownCount() === 0) return true;
      }
      if (!changed) break;
    }
    if (unknownCount() === 0) return true;
    const pick = pickBranchLine();
    if (!pick || pick.count === 0) return false;
    const ln = lines[pick.li];
    extract(ln);
    const logOdds = new Float64Array(ln.n);
    for (let i = 0; i < ln.n; i++) {
      const b = beliefs ? beliefs[cellIndex(ln, i)] : 0.5;
      const p = Math.min(0.999, Math.max(0.001, b));
      logOdds[i] = Math.log(p / (1 - p));
    }
    if (pick.count > 600) {
      let cell = -1, bestScore = -Infinity;
      for (let i = 0; i < ln.n; i++) {
        if (vals[i] !== UNKNOWN) continue;
        const s = -Math.abs(logOdds[i]) + rand() * 0.01;
        if (s > bestScore) { bestScore = s; cell = cellIndex(ln, i); }
      }
      if (cell < 0) return false;
      const order = beliefs && beliefs[cell] < 0.5 ? [EMPTY, FILLED] : [FILLED, EMPTY];
      for (const v of order) {
        const cp = trail.length;
        setCell(cell, v);
        let ok = false;
        try { ok = propagate(); } catch (e) { undo(cp); throw e; }
        if (ok && search(depth + 1)) return true;
        undo(cp);
        if (exhausted) return false;
      }
      return false;
    }
    const completions = enumerateCompletions(ln.L, vals, ln.n, 600);
    const scored = completions.map((comp, order) => {
      let score = 0;
      for (let i = 0; i < ln.n; i++) score += comp[i] === FILLED ? logOdds[i] : -logOdds[i];
      return { comp, score: score + rand() * 0.5, order };
    });
    scored.sort((a, b) => b.score - a.score || a.order - b.order);
    for (const { comp } of scored) {
      const cp = trail.length;
      let ok = true;
      for (let i = 0; i < ln.n; i++) {
        if (!setCell(cellIndex(ln, i), comp[i])) { ok = false; break; }
      }
      if (ok) { try { ok = propagate(); } catch (e) { undo(cp); throw e; } }
      if (ok && search(depth + 1)) return true;
      undo(cp);
      if (exhausted) return false;
    }
    return false;
  }

  // ---------- belief propagation + decimation ----------
  const bpF = new Float64Array(256 * 256);
  const bpB = new Float64Array(256 * 256);
  const bpBlockW = new Float64Array(256 * 256);
  function lineMarginals(clue, q, n, outP) {
    const m = clue.length;
    const stride = n + 1;
    const wF = new Float64Array(n);
    const wE = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      const qq = Math.min(1 - 1e-9, Math.max(1e-9, q[i]));
      wF[i] = qq; wE[i] = 1 - qq;
    }
    // block weights per (k,s)
    for (let k = 0; k < m; k++) {
      const len = clue[k];
      let prod = 1;
      for (let s = 0; s + len <= n; s++) {
        if (s === 0) { prod = 1; for (let j = 0; j < len; j++) prod *= wF[j]; }
        else prod = prod / wF[s - 1] * wF[s + len - 1];
        bpBlockW[k * stride + s] = prod;
      }
    }
    bpF[0] = 1;
    for (let i = 1; i <= n; i++) bpF[i] = bpF[i - 1] * wE[i - 1];
    for (let k = 1; k <= m; k++) {
      const len = clue[k - 1];
      bpF[k * stride] = 0;
      for (let i = 1; i <= n; i++) {
        let v = bpF[k * stride + i - 1] * wE[i - 1];
        const s = i - 1 - len;
        if (s >= 0) v += bpF[(k - 1) * stride + s] * bpBlockW[(k - 1) * stride + s] * wE[i - 1];
        bpF[k * stride + i] = v;
      }
    }
    bpB[m * stride + n] = 1;
    for (let i = n - 1; i >= 0; i--) bpB[m * stride + i] = bpB[m * stride + i + 1] * wE[i];
    for (let k = m - 1; k >= 0; k--) {
      const len = clue[k];
      bpB[k * stride + n] = 0;
      for (let i = n - 1; i >= 0; i--) {
        let v = wE[i] * bpB[k * stride + i + 1];
        if (i + len <= n) {
          const rest = i + len < n ? wE[i + len] * bpB[(k + 1) * stride + i + len + 1] : (k + 1 === m ? 1 : 0);
          v += bpBlockW[k * stride + i] * rest;
        }
        bpB[k * stride + i] = v;
      }
    }
    const Z = bpB[0];
    if (!(Z > 0)) return false;
    for (let i = 0; i < n; i++) outP[i] = 0;
    for (let k = 0; k < m; k++) {
      const len = clue[k];
      for (let s = 0; s + len <= n; s++) {
        const rest = s + len < n ? wE[s + len] * bpB[(k + 1) * stride + s + len + 1] : (k + 1 === m ? 1 : 0);
        const w = bpF[k * stride + s] * bpBlockW[k * stride + s] * rest / Z;
        for (let i = s; i < s + len; i++) outP[i] += w;
      }
    }
    return true;
  }


  function computeBeliefs(iters) {
    const pR = new Float64Array(W * H).fill(0.5);
    const pC = new Float64Array(W * H).fill(0.5);
    const q = new Float64Array(maxN);
    const outP = new Float64Array(maxN);
    const belief = new Float64Array(W * H).fill(0.5);
    for (let it = 0; it < iters; it++) {
      let maxDelta = 0;
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) q[c] = grid[r * W + c] === FILLED ? 1 : grid[r * W + c] === EMPTY ? 0 : pC[r * W + c];
        if (!lineMarginals(rowClues[r], q, W, outP)) return belief;
        for (let c = 0; c < W; c++) {
          const idx = r * W + c;
          const nv = 0.5 * pR[idx] + 0.5 * outP[c];
          maxDelta = Math.max(maxDelta, Math.abs(nv - pR[idx]));
          pR[idx] = nv;
        }
      }
      for (let c = 0; c < W; c++) {
        for (let r = 0; r < H; r++) q[r] = grid[r * W + c] === FILLED ? 1 : grid[r * W + c] === EMPTY ? 0 : pR[r * W + c];
        if (!lineMarginals(colClues[c], q, H, outP)) return belief;
        for (let r = 0; r < H; r++) {
          const idx = r * W + c;
          const nv = 0.5 * pC[idx] + 0.5 * outP[r];
          maxDelta = Math.max(maxDelta, Math.abs(nv - pC[idx]));
          pC[idx] = nv;
        }
      }
      if (maxDelta < 1e-5) break;
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === FILLED) belief[i] = 1;
      else if (grid[i] === EMPTY) belief[i] = 0;
      else {
        const a = pR[i], b = pC[i];
        const num = a * b;
        belief[i] = num / (num + (1 - a) * (1 - b) + 1e-300);
      }
    }
    return belief;
  }

  enqueueAll();
  let solved = false;
  try {
    if (propagate()) {
      for (let round = 0; round < 3; round++) {
        if (unknownCount() === 0) break;
        const res = probeRound(44);
        if (res === 'contra' || res === false) break;
      }
      let seed = 2166136261;
      for (const clue of [...rowClues, ...colClues]) for (const v of clue) { seed ^= v + 1; seed = Math.imul(seed, 16777619); }
      rngState = seed | 0;
      beliefs = computeBeliefs(40);
      solved = false;
      if (!solved) {
        // Exact search with restarts as fallback.
        const rootCheckpoint = trail.length;
        for (let restart = 0; restart < 40 && !solved; restart++) {
          rngState = (seed + restart * 2654435761) | 0;
          restartNodes = 0;
          restartCap = Math.floor(4000 * Math.pow(1.8, restart));
          exhausted = false;
          solved = search(0);
          if (!solved) undo(rootCheckpoint);
          if (lineSolves > solveBudget) break;
        }
      }
    }
  } catch (e) {
    if (!(e instanceof BudgetError)) throw e;
  }
  return { grid, solved };
}

// ---------- I/O ----------
function parsePuzzle(text) {
  const lines = text.split(/\r?\n/).filter((l) => l.trim().length > 0);
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (l) => {
    const nums = l.trim().split(/\s+/).map(Number);
    return nums.length === 1 && nums[0] === 0 ? [] : nums;
  };
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c]));
  return { W, H, rowClues, colClues };
}

function main() {
  const ids = readdirSync(IN).sort();
  for (const id of ids) {
    let text;
    try { text = readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'); } catch { continue; }
    const { W, H, rowClues, colClues } = parsePuzzle(text);
    let grid;
    try {
      grid = solvePuzzle(W, H, rowClues, colClues).grid;
    } catch {
      grid = new Int8Array(W * H);
    }
    const rows = [];
    for (let r = 0; r < H; r++) {
      let line = '';
      for (let c = 0; c < W; c++) line += grid[r * W + c] === FILLED ? '#' : '.';
      rows.push(line);
    }
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
  }
}

main();

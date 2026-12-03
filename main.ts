import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const G = { left: 1000000 };

function buildDFA(clue) {
  const k = clue.length;
  const off = [0];
  for (let j = 0; j < k; j++) off.push(off[j] + clue[j] + 1);
  const S = off[k] + 1;
  const fillTo = new Int32Array(S).fill(-1), emptyTo = new Int32Array(S).fill(-1);
  for (let j = 0; j <= k; j++) {
    const maxT = j < k ? clue[j] : 0;
    for (let t = 0; t <= maxT; t++) {
      const s = off[j] + t;
      if (j < k && t < clue[j]) fillTo[s] = off[j] + t + 1;
      if (t === 0) emptyTo[s] = s;
      else if (j < k && t === clue[j]) emptyTo[s] = off[j + 1];
    }
  }
  const accept = new Uint8Array(S);
  accept[off[k]] = 1;
  if (k > 0) accept[off[k - 1] + clue[k - 1]] = 1;
  let T0 = 0n, END = 0n;
  for (let j = 0; j <= k; j++) T0 |= 1n << BigInt(off[j]);
  for (let j = 0; j < k; j++) END |= 1n << BigInt(off[j] + clue[j]);
  const ALL = (1n << BigInt(S)) - 1n;
  const FILL = ALL & ~END & ~(1n << BigInt(off[k]));
  let ACC = 1n << BigInt(off[k]);
  if (k > 0) ACC |= 1n << BigInt(off[k - 1] + clue[k - 1]);
  return { S, fillTo, emptyTo, accept, T0, END, FILL, ACC };
}

function lineMarginals(w, d, n) {
  const S = d.S;
  const fwd = new Float64Array((n + 1) * S), bwd = new Float64Array((n + 1) * S);
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    let sum = 0;
    for (let s = 0; s < S; s++) {
      const v = fwd[i * S + s]; if (!v) continue;
      if (d.fillTo[s] >= 0) fwd[(i + 1) * S + d.fillTo[s]] += v * w[i * 2 + 1];
      if (d.emptyTo[s] >= 0) fwd[(i + 1) * S + d.emptyTo[s]] += v * w[i * 2];
    }
    for (let s = 0; s < S; s++) sum += fwd[(i + 1) * S + s];
    if (sum > 0) for (let s = 0; s < S; s++) fwd[(i + 1) * S + s] /= sum;
  }
  for (let s = 0; s < S; s++) bwd[n * S + s] = d.accept[s];
  for (let i = n - 1; i >= 0; i--) {
    let sum = 0;
    for (let s = 0; s < S; s++) {
      let v = 0;
      if (d.fillTo[s] >= 0) v += w[i * 2 + 1] * bwd[(i + 1) * S + d.fillTo[s]];
      if (d.emptyTo[s] >= 0) v += w[i * 2] * bwd[(i + 1) * S + d.emptyTo[s]];
      bwd[i * S + s] = v; sum += v;
    }
    if (sum > 0) for (let s = 0; s < S; s++) bwd[i * S + s] /= sum;
  }
  const m = new Float64Array(n * 2);
  for (let i = 0; i < n; i++) {
    for (let s = 0; s < S; s++) {
      const v = fwd[i * S + s]; if (!v) continue;
      if (d.fillTo[s] >= 0) m[i * 2 + 1] += v * w[i * 2 + 1] * bwd[(i + 1) * S + d.fillTo[s]];
      if (d.emptyTo[s] >= 0) m[i * 2] += v * w[i * 2] * bwd[(i + 1) * S + d.emptyTo[s]];
    }
  }
  return m;
}

function solve(W, H, rowClues, colClues) {
  const N = W * H;
  const rowD = rowClues.map(buildDFA), colD = colClues.map(buildDFA);
  let filledTotal = 0;
  for (const c of rowClues) for (const v of c) filledTotal += v;
  const density = filledTotal / N;
  const prior = Math.log(density / (1 - density));
  const rowMsg = new Float64Array(N), colMsg = new Float64Array(N);
  const w = new Float64Array(Math.max(W, H) * 2);
  const updateLine = (isRow, p, msgOut, msgIn) => {
    const len = isRow ? W : H, d = isRow ? rowD[p] : colD[p];
    for (let t = 0; t < len; t++) {
      const idx = isRow ? p * W + t : t * W + p;
      const L = msgIn[idx] + prior;
      const e = Math.exp(Math.max(-30, Math.min(30, L)));
      w[t * 2] = 1 / (1 + e); w[t * 2 + 1] = e / (1 + e);
    }
    const m = lineMarginals(w, d, len);
    for (let t = 0; t < len; t++) {
      const idx = isRow ? p * W + t : t * W + p;
      const m0 = m[t * 2] + 1e-300, m1 = m[t * 2 + 1] + 1e-300;
      const ratio = (m1 / w[t * 2 + 1]) / (m0 / w[t * 2]);
      const newMsg = Math.max(-30, Math.min(30, Math.log(ratio)));
      msgOut[idx] = 0.5 * msgOut[idx] + 0.5 * newMsg;
    }
  };
  const belief = new Float64Array(N);
  const snapshots = [];
  for (let iter = 0; iter < 60; iter++) {
    for (let y = 0; y < H; y++) updateLine(true, y, rowMsg, colMsg);
    for (let x = 0; x < W; x++) updateLine(false, x, colMsg, rowMsg);
    if (iter === 14 || iter === 24 || iter === 39 || iter === 59) {
      for (let i = 0; i < N; i++) belief[i] = rowMsg[i] + colMsg[i] + prior;
      snapshots.push(Float64Array.from(belief));
    }
  }

  const grid = new Int8Array(N);
  const trail = [];
  const setCell = (idx, v) => { trail.push(idx); grid[idx] = v; };
  const undo = (mark) => { while (trail.length > mark) grid[trail.pop()] = 0; };
  const lineCache = new Map();
  const solveLine = (cells, m, out, key) => {
    const hit = lineCache.get(key);
    if (hit !== undefined) { if (hit === null) return false; out.set(hit); return true; }
    G.left -= 11;
    const n = cells.length;
    const F = new Array(n + 1); F[0] = 1n;
    for (let i = 0; i < n; i++) {
      const c = cells[i]; let v = 0n;
      if (c !== 2) v |= (F[i] & m.FILL) << 1n;
      if (c !== 1) v |= (F[i] & m.T0) | ((F[i] & m.END) << 1n);
      F[i + 1] = v;
    }
    if ((F[n] & m.ACC) === 0n) { lineCache.set(key, null); return false; }
    const B = new Array(n + 1); B[n] = m.ACC;
    for (let i = n - 1; i >= 0; i--) {
      const c = cells[i]; let v = 0n;
      if (c !== 2) v |= (B[i + 1] >> 1n) & m.FILL;
      if (c !== 1) v |= (B[i + 1] & m.T0) | ((B[i + 1] >> 1n) & m.END);
      B[i] = v;
    }
    for (let i = 0; i < n; i++) {
      const canF = (F[i] & m.FILL & (B[i + 1] >> 1n)) !== 0n;
      const canE = ((F[i] & m.T0 & B[i + 1]) | (F[i] & m.END & (B[i + 1] >> 1n))) !== 0n;
      if (!canF && !canE) { lineCache.set(key, null); return false; }
      out[i] = canF && canE ? cells[i] : canF ? 1 : 2;
    }
    lineCache.set(key, Int8Array.from(out.subarray(0, n)));
    return true;
  };
  const propagate = (dirty) => {
    const queue = [...dirty]; const inQ = new Uint8Array(H + W);
    for (const d of dirty) inQ[d] = 1;
    const line = new Int8Array(Math.max(W, H)), out = new Int8Array(Math.max(W, H));
    while (queue.length) {
      const li = queue.pop(); inQ[li] = 0;
      const isRow = li < H, p = isRow ? li : li - H, len = isRow ? W : H;
      for (let t = 0; t < len; t++) line[t] = isRow ? grid[p * W + t] : grid[t * W + p];
      const key = li + ':' + String.fromCharCode(...line.subarray(0, len));
      if (!solveLine(line.subarray(0, len), isRow ? rowD[p] : colD[p], out, key)) return false;
      for (let t = 0; t < len; t++) {
        const idx = isRow ? p * W + t : t * W + p;
        if (grid[idx] === 0 && out[t] !== 0) {
          setCell(idx, out[t]);
          const other = isRow ? H + t : t;
          if (!inQ[other]) { inQ[other] = 1; queue.push(other); }
        }
      }
    }
    return true;
  };
  const allLines = () => Array.from({ length: H + W }, (_, i) => i);
  const cellLines = (idx) => [(idx / W) | 0, H + (idx % W)];
  let nodes = 0;
  let nodeCap = 2000;
  const search = (dirty) => {
    if (++nodes > nodeCap || --G.left < 0) return false;
    if (!propagate(dirty)) return false;
    let best = -1, bestAbs = -1;
    for (let i = 0; i < N; i++) if (!grid[i]) { const a = Math.abs(belief[i]); if (a > bestAbs) { bestAbs = a; best = i; } }
    if (best < 0) return true;
    const first = belief[best] > 0 ? 1 : 2;
    for (const v of [first, 3 - first]) {
      const mark = trail.length;
      setCell(best, v);
      if (search(cellLines(best))) return true;
      undo(mark);
      if (nodes > nodeCap) return false;
    }
    return false;
  };
  let solved = false;
  for (const cap of [2000, 8000, 20000]) {
    nodeCap = cap;
    for (let s = 0; s < snapshots.length && !solved && G.left > 0; s++) {
      nodes = 0;
      while (trail.length) grid[trail.pop()] = 0;
      belief.set(snapshots[s]);
      solved = search(allLines());
    }
    if (solved || G.left <= 0) break;
  }
  if (!solved) {
    for (let i = 0; i < N; i++) if (!grid[i]) grid[i] = belief[i] > 0 ? 1 : 2;
  }
  return grid;
}

for (const id of readdirSync(IN).sort()) {
  const text = readFileSync(join(IN, id, 'puzzle.txt'), 'utf8');
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rowClues = lines.slice(1, 1 + H).map(clue);
  const colClues = lines.slice(1 + H, 1 + H + W).map(clue);
  const grid = solve(W, H, rowClues, colClues);
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === 1 ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
}

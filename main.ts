// Divide-and-concur nonogram solver: two replicas (rows and columns), Euclidean line
// projections by DP, deterministic restart schedule, work budget in cells (never clock).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const SCHED = [
  [0.75, 1], [0.6, 1], [0.9, 1], [0.75, 2], [0.6, 2], [0.9, 2],
  [0.75, 3], [0.6, 3], [0.9, 3], [0.75, 4], [0.9, 4], [0.6, 4],
  [0.7, 5], [0.8, 5], [0.65, 6], [0.85, 6],
];
const CAP = 2200;       // iterations per attempt
const BUDGET = 1800000; // sum of iterations * (w + h) over the whole set

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => { const t = l.trim(); return t === '0' ? [] : t.split(/\s+/).map(Number); };
  return { w, h, rows: lines.slice(1, 1 + h).map(clue), cols: lines.slice(1 + h, 1 + h + w).map(clue) };
}

// Nearest binary line satisfying clue, by DP on 1 - 2x weights.
const wbuf = new Float64Array(128);
const dp = new Float64Array(128 * 96);
const ch = new Uint8Array(128 * 96);
function projLine(clue, x, n, out) {
  const k = clue.length, stride = n + 2;
  for (let i = 0; i < n; i++) wbuf[i] = 1 - 2 * x[i];
  for (let i = 0; i <= n + 1; i++) dp[k * stride + i] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n; i >= 0; i--) {
      const skip = i < n ? dp[j * stride + i + 1] : Infinity;
      let fill = 0;
      for (let t = i; t < i + len && t < n; t++) fill += wbuf[t];
      let place = Infinity;
      if (i + len <= n) {
        if (j + 1 < k) { if (i + len + 1 <= n) place = fill + dp[(j + 1) * stride + i + len + 1]; }
        else place = fill;
      }
      if (place <= skip) { dp[j * stride + i] = place; ch[j * stride + i] = 1; }
      else { dp[j * stride + i] = skip; ch[j * stride + i] = 0; }
    }
  }
  let i = 0, j = 0;
  while (j < k && i <= n) {
    if (ch[j * stride + i]) {
      const len = clue[j];
      for (let t = i; t < i + len; t++) out[t] = 1;
      i += len; j++;
      if (j < k) { if (i < n) out[i] = 0; i++; }
    } else { if (i < n) out[i] = 0; i++; }
  }
  for (; i < n; i++) out[i] = 0;
}

function makeProj(p) {
  const { w, h } = p;
  const t = new Float64Array(Math.max(w, h));
  const o = new Uint8Array(Math.max(w, h));
  return {
    rows: (x, out) => {
      for (let y = 0; y < h; y++) {
        for (let k = 0; k < w; k++) t[k] = x[y * w + k];
        projLine(p.rows[y], t, w, o);
        for (let k = 0; k < w; k++) out[y * w + k] = o[k];
      }
    },
    cols: (x, out) => {
      for (let xx = 0; xx < w; xx++) {
        for (let y = 0; y < h; y++) t[y] = x[y * w + xx];
        projLine(p.cols[xx], t, h, o);
        for (let y = 0; y < h; y++) out[y * w + xx] = o[y];
      }
    },
  };
}

// Gravel-Elser divide and concur in product space, beta in (0, 1].
function attempt(p, S, iters, beta, seed) {
  const N = p.w * p.h;
  let s = seed >>> 0 || 1;
  const rnd = () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s / 4294967296; };
  const r = new Float64Array(N), c = new Float64Array(N), avg = new Float64Array(N);
  const yr = new Float64Array(N), yc = new Float64Array(N), pr = new Float64Array(N), pc = new Float64Array(N);
  for (let i = 0; i < N; i++) { r[i] = 0.02 + 0.96 * rnd(); c[i] = 0.02 + 0.96 * rnd(); }
  const k2 = 1 / beta;
  for (let it = 0; it < iters; it++) {
    for (let i = 0; i < N; i++) avg[i] = 0.5 * (r[i] + c[i]);
    for (let i = 0; i < N; i++) { yr[i] = avg[i] + k2 * (avg[i] - r[i]); yc[i] = avg[i] + k2 * (avg[i] - c[i]); }
    S.rows(yr, pr); S.cols(yc, pc);
    let d = 0;
    for (let i = 0; i < N; i++) if (pr[i] !== pc[i]) { d = 1; break; }
    if (!d) return { grid: pr, it: it + 1 };
    for (let i = 0; i < N; i++) { r[i] += beta * (pr[i] - avg[i]); c[i] += beta * (pc[i] - avg[i]); }
  }
  return { it: iters };
}

const puzzles = [];
for (const id of readdirSync(INPUT).sort()) {
  let text;
  try { text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'); } catch { continue; }
  puzzles.push({ id, p: parsePuzzle(text) });
}

let left = BUDGET;
const solved = new Map();
for (let pass = 0; pass < 2; pass++) {
  const todo = puzzles.filter((e) => !solved.get(e.id));
  for (let idx = 0; idx < todo.length; idx++) {
    const { id, p } = todo[idx];
    const S = makeProj(p);
    const per = p.w + p.h;
    const share = left / (todo.length - idx);
    let spent = 0, grid = null;
    for (const [beta, seed] of SCHED) {
      const cap = Math.min(CAP, Math.floor(Math.min(share - spent, left - spent) / per));
      if (cap < 150) break;
      const r = attempt(p, S, cap, beta, seed + pass * 10);
      spent += r.it * per;
      if (r.grid) { grid = r.grid; break; }
    }
    left -= spent;
    if (grid) solved.set(id, grid); else if (!solved.has(id)) solved.set(id, null);
  }
}

mkdirSync(OUTPUT, { recursive: true });
for (const { id, p } of puzzles) {
  const g = solved.get(id);
  let text = '';
  for (let y = 0; y < p.h; y++) {
    for (let x = 0; x < p.w; x++) text += g && g[y * p.w + x] ? '#' : '.';
    text += '\n';
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), text);
}

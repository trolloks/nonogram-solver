// Nonogram solver: bit-parallel line propagation, full probing, gains-guided DFS with restarts.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Bit-parallel nonogram line solver (port of nonosolve's linesolve.h) on 3x32-bit words.
const NW = 3, NB = 96;

function zero(a, o) { a[o] = 0; a[o + 1] = 0; a[o + 2] = 0; }
function copy(a, o, b, p) { a[o] = b[p]; a[o + 1] = b[p + 1]; a[o + 2] = b[p + 2]; }
function and3(out, o, a, i, b, j) { out[o] = a[i] & b[j]; out[o + 1] = a[i + 1] & b[j + 1]; out[o + 2] = a[i + 2] & b[j + 2]; }
function or3(out, o, a, i, b, j) { out[o] = a[i] | b[j]; out[o + 1] = a[i + 1] | b[j + 1]; out[o + 2] = a[i + 2] | b[j + 2]; }
function xor3(out, o, a, i, b, j) { out[o] = a[i] ^ b[j]; out[o + 1] = a[i + 1] ^ b[j + 1]; out[o + 2] = a[i + 2] ^ b[j + 2]; }
function andnot3(out, o, a, i, b, j) { out[o] = a[i] & ~b[j]; out[o + 1] = a[i + 1] & ~b[j + 1]; out[o + 2] = a[i + 2] & ~b[j + 2]; }
function not3(out, o, a, i) { out[o] = ~a[i]; out[o + 1] = ~a[i + 1]; out[o + 2] = ~a[i + 2]; }
function nonZero(a, o) { return (a[o] | a[o + 1] | a[o + 2]) !== 0; }
function testBit(a, o, i) { return (a[o + (i >> 5)] >>> (i & 31)) & 1; }
function setBit(a, o, i) { a[o + (i >> 5)] |= 1 << (i & 31); }
function ones(a, o, n) {
  a[o] = n >= 32 ? 0xFFFFFFFF : n <= 0 ? 0 : (1 << n) - 1;
  a[o + 1] = n >= 64 ? 0xFFFFFFFF : n <= 32 ? 0 : (1 << (n - 32)) - 1;
  a[o + 2] = n >= 96 ? 0xFFFFFFFF : n <= 64 ? 0 : (1 << (n - 64)) - 1;
}
function shl3(out, o, a, i, s) {
  if (s >= NB) { zero(out, o); return; }
  const ws = s >> 5, bs = s & 31;
  let x0 = 0, x1 = 0, x2 = 0;
  if (bs === 0) {
    if (ws === 0) { x0 = a[i]; x1 = a[i + 1]; x2 = a[i + 2]; }
    else if (ws === 1) { x1 = a[i]; x2 = a[i + 1]; }
    else if (ws === 2) { x2 = a[i]; }
  } else {
    if (ws === 0) { x0 = a[i] << bs; x1 = (a[i + 1] << bs) | (a[i] >>> (32 - bs)); x2 = (a[i + 2] << bs) | (a[i + 1] >>> (32 - bs)); }
    else if (ws === 1) { x1 = a[i] << bs; x2 = (a[i + 1] << bs) | (a[i] >>> (32 - bs)); }
    else { x2 = a[i] << bs; }
  }
  out[o] = x0 >>> 0; out[o + 1] = x1 >>> 0; out[o + 2] = x2 >>> 0;
}
function shr3(out, o, a, i, s) {
  if (s >= NB) { zero(out, o); return; }
  const ws = s >> 5, bs = s & 31;
  let x0 = 0, x1 = 0, x2 = 0;
  if (bs === 0) {
    if (ws === 0) { x0 = a[i]; x1 = a[i + 1]; x2 = a[i + 2]; }
    else if (ws === 1) { x0 = a[i + 1]; x1 = a[i + 2]; }
    else if (ws === 2) { x0 = a[i + 2]; }
  } else {
    if (ws === 0) { x0 = (a[i] >>> bs) | (a[i + 1] << (32 - bs)); x1 = (a[i + 1] >>> bs) | (a[i + 2] << (32 - bs)); x2 = a[i + 2] >>> bs; }
    else if (ws === 1) { x0 = (a[i + 1] >>> bs) | (a[i + 2] << (32 - bs)); x1 = a[i + 2] >>> bs; }
    else { x0 = a[i + 2] >>> bs; }
  }
  out[o] = x0 >>> 0; out[o + 1] = x1 >>> 0; out[o + 2] = x2 >>> 0;
}
function add3(out, o, a, i, b, j) {
  let s = a[i] + b[j];
  const x0 = s >>> 0;
  let c = s > 0xFFFFFFFF ? 1 : 0;
  s = a[i + 1] + b[j + 1] + c;
  const x1 = s >>> 0;
  c = s > 0xFFFFFFFF ? 1 : 0;
  s = a[i + 2] + b[j + 2] + c;
  out[o] = x0; out[o + 1] = x1; out[o + 2] = s >>> 0;
}
function rev32(x) {
  x = ((x >>> 1) & 0x55555555) | ((x & 0x55555555) << 1);
  x = ((x >>> 2) & 0x33333333) | ((x & 0x33333333) << 2);
  x = ((x >>> 4) & 0x0F0F0F0F) | ((x & 0x0F0F0F0F) << 4);
  x = ((x >>> 8) & 0x00FF00FF) | ((x & 0x00FF00FF) << 8);
  return ((x >>> 16) | (x << 16)) >>> 0;
}
function mirror3(out, o, a, i, n) {
  // reverse 96 bits, then shift right by 95-n
  const r0 = rev32(a[i + 2]), r1 = rev32(a[i + 1]), r2 = rev32(a[i]);
  out[o] = r0; out[o + 1] = r1; out[o + 2] = r2;
  shr3(out, o, out, o, 95 - n);
}

const MAXK = 40;
const St = new Uint32Array(3 * (MAXK + 1));
const P = new Uint32Array(3 * (MAXK + 1));
const R = new Uint32Array(3 * (MAXK + 1));
const St2 = new Uint32Array(3 * (MAXK + 1));
const P2 = new Uint32Array(3 * (MAXK + 1));
const R2 = new Uint32Array(3 * (MAXK + 1));
const T1 = new Uint32Array(3), T2 = new Uint32Array(3), T3 = new Uint32Array(3), T4 = new Uint32Array(3), T5 = new Uint32Array(3);
const Bm = new Uint32Array(3), Wm = new Uint32Array(3), NBm = new Uint32Array(3);
const A = new Uint32Array(3), Bx = new Uint32Array(3);

function solveLineBit(line, n, clue, out) {
  const k = clue.length;
  // build B, W masks
  zero(A, 0); zero(Bx, 0);
  for (let i = 0; i < n; i++) {
    if (line[i] === 1) A[i >> 5] |= 1 << (i & 31);
    else if (line[i] === 2) Bx[i >> 5] |= 1 << (i & 31);
  }
  const B = A, W = Bx;
  // NB = ~B
  const NBv = T5; not3(NBv, 0, B, 0);
  const onesN = T4; ones(onesN, 0, n);
  const NWm = T3; andnot3(NWm, 0, onesN, 0, W, 0); // ~W & ones(n)
  const lim = new Uint32Array(3); ones(lim, 0, n + 2);
  // forward
  function forward(clueArr, ck, BB, WW, StA, PA, RA) {
    zero(PA, 0); setBit(PA, 0, 0);
    // R[0] = fillRight(P[0], NB) & lim
    and3(T1, 0, PA, 0, NBv, 0);       // E = S & M
    add3(T2, 0, NBv, 0, T1, 0);       // M + E
    xor3(T2, 0, T2, 0, NBv, 0);       // ^ M
    or3(RA, 0, T2, 0, PA, 0);         // | S
    and3(RA, 0, RA, 0, lim, 0);
    for (let j = 0; j < ck; j++) {
      const cj = clueArr[j];
      // St[j] = R[j] & runs(NWm,cj) & (NB >> cj)
      // runs: r = NWm; len=1; while 2len<=cj { r &= r>>len; len*=2 } if len<cj r &= r>>(cj-len)
      copy(T1, 0, NWm, 0);
      let len = 1;
      while (2 * len <= cj) { shr3(T2, 0, T1, 0, len); and3(T1, 0, T1, 0, T2, 0); len *= 2; }
      if (len < cj) { shr3(T2, 0, T1, 0, cj - len); and3(T1, 0, T1, 0, T2, 0); }
      const rj = j * 3;
      and3(StA, rj, RA, rj, T1, 0);
      shr3(T2, 0, NBv, 0, cj);
      and3(StA, rj, StA, rj, T2, 0);
      if (!nonZero(StA, rj)) return false;
      shl3(PA, (j + 1) * 3, StA, rj, cj + 1);
      // R[j+1] = fillRight(P[j+1], NB) & lim
      and3(T1, 0, PA, (j + 1) * 3, NBv, 0);
      add3(T2, 0, NBv, 0, T1, 0);
      xor3(T2, 0, T2, 0, NBv, 0);
      or3(RA, (j + 1) * 3, T2, 0, PA, (j + 1) * 3);
      and3(RA, (j + 1) * 3, RA, (j + 1) * 3, lim, 0);
    }
    return true;
  }
  if (!forward(clue, k, B, W, St, P, R)) return false;
  if (!testBit(R, k * 3, n + 1)) return false;
  // backward on mirrored line
  const rc = new Int32Array(k);
  for (let j = 0; j < k; j++) rc[j] = clue[k - 1 - j];
  // Bm = mirror(B,n) >> 1 ; Wm = mirror(W,n) >> 1
  mirror3(Bm, 0, B, 0, n); shr3(Bm, 0, Bm, 0, 1);
  mirror3(Wm, 0, W, 0, n); shr3(Wm, 0, Wm, 0, 1);
  not3(NBm, 0, Bm, 0);
  // For the backward forward() call, NWm/lim/NBv are shared; rebuild for mirrored
  // Save current NWm/lim/NBv? forward uses the globals NBv, NWm, lim. Recompute for mirrored line:
  const NBvSave = T5; // same B? no, mirrored B differs
  // Inline a second forward with the mirrored parameters
  function forwardM() {
    // NBm used; NWm2 = ~Wm & ones(n); lim same
    const NWm2 = new Uint32Array(3); andnot3(NWm2, 0, onesN, 0, Wm, 0);
    zero(P2, 0); setBit(P2, 0, 0);
    and3(T1, 0, P2, 0, NBm, 0); add3(T2, 0, NBm, 0, T1, 0); xor3(T2, 0, T2, 0, NBm, 0); or3(R2, 0, T2, 0, P2, 0); and3(R2, 0, R2, 0, lim, 0);
    for (let j = 0; j < k; j++) {
      const cj = rc[j];
      copy(T1, 0, NWm2, 0);
      let len = 1;
      while (2 * len <= cj) { shr3(T2, 0, T1, 0, len); and3(T1, 0, T1, 0, T2, 0); len *= 2; }
      if (len < cj) { shr3(T2, 0, T1, 0, cj - len); and3(T1, 0, T1, 0, T2, 0); }
      const rj = j * 3;
      and3(St2, rj, R2, rj, T1, 0);
      shr3(T2, 0, NBm, 0, cj);
      and3(St2, rj, St2, rj, T2, 0);
      if (!nonZero(St2, rj)) return false;
      shl3(P2, (j + 1) * 3, St2, rj, cj + 1);
      and3(T1, 0, P2, (j + 1) * 3, NBm, 0); add3(T2, 0, NBm, 0, T1, 0); xor3(T2, 0, T2, 0, NBm, 0); or3(R2, (j + 1) * 3, T2, 0, P2, (j + 1) * 3); and3(R2, (j + 1) * 3, R2, (j + 1) * 3, lim, 0);
    }
    return true;
  }
  if (!forwardM()) return false;
  const cellsN = new Uint32Array(3); ones(cellsN, 0, n);
  const lim1 = new Uint32Array(3); ones(lim1, 0, n + 1);
  const canB = new Uint32Array(3), canW = new Uint32Array(3);
  for (let j = 0; j < k; j++) {
    // T = mirror(R2[k-1-j] & lim1, n)
    and3(T1, 0, R2, (k - 1 - j) * 3, lim1, 0);
    mirror3(T1, 0, T1, 0, n);
    // V = St[j] & (T >> c[j])
    shr3(T2, 0, T1, 0, clue[j]);
    and3(T3, 0, St, j * 3, T2, 0);
    // canB |= spread(V, c[j])
    copy(T4, 0, T3, 0);
    let len = 1;
    while (2 * len <= clue[j]) { shl3(T2, 0, T4, 0, len); or3(T4, 0, T4, 0, T2, 0); len *= 2; }
    if (len < clue[j]) { shl3(T2, 0, T4, 0, clue[j] - len); or3(T4, 0, T4, 0, T2, 0); }
    or3(canB, 0, canB, 0, T4, 0);
  }
  for (let j = 0; j <= k; j++) {
    // G = (j==0 ? R[0] : (P[j]>>1 | R[j])) & NB & cellsN
    if (j === 0) copy(T1, 0, R, 0);
    else { shr3(T1, 0, P, j * 3, 1); or3(T1, 0, T1, 0, R, j * 3); }
    andnot3(T1, 0, T1, 0, B, 0); and3(T1, 0, T1, 0, cellsN, 0);
    const m = k - j;
    if (m === 0) copy(T2, 0, R2, 0);
    else { shr3(T2, 0, P2, m * 3, 1); or3(T2, 0, T2, 0, R2, m * 3); }
    andnot3(T2, 0, T2, 0, Bm, 0); and3(T2, 0, T2, 0, cellsN, 0);
    mirror3(T2, 0, T2, 0, n); shr3(T2, 0, T2, 0, 1);
    and3(T3, 0, T1, 0, T2, 0);
    or3(canW, 0, canW, 0, T3, 0);
  }
  and3(canB, 0, canB, 0, cellsN, 0);
  and3(canW, 0, canW, 0, cellsN, 0);
  // outB = cellsN & ~canW ; outW = cellsN & ~canB
  const outB = new Uint32Array(3), outW = new Uint32Array(3);
  andnot3(outB, 0, cellsN, 0, canW, 0);
  andnot3(outW, 0, cellsN, 0, canB, 0);
  for (let w = 0; w < 3; w++) {
    if ((outB[w] & W[w]) !== 0 || (outW[w] & B[w]) !== 0) return false;
  }
  for (let i = 0; i < n; i++) {
    const b = testBit(outB, 0, i), w2 = testBit(outW, 0, i);
    if (b && w2) return false;
    out[i] = b ? 1 : w2 ? 2 : 0;
  }
  return true;
}

function parsePuzzle(text) {
  const ls = text.trim().split('\n');
  const [w, h] = ls[0].split(' ').map(Number);
  const cl = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { w, h, rows: ls.slice(1, 1 + h).map(cl), cols: ls.slice(1 + h, 1 + h + w).map(cl) };
}

const solveLine = solveLineBit;
const U = 0, B = 1, W = 2;

function makeEngine(p, maxProbes = Infinity) {
  const { w: Wd, h: H, rows, cols } = p;
  const N = Wd * H;
  const grid = new Uint8Array(N);
  const rowUnk = new Int32Array(H).fill(Wd);
  const colUnk = new Int32Array(Wd).fill(H);
  const rowDirty = new Uint8Array(H), colDirty = new Uint8Array(Wd);
  const rbuf = new Uint8Array(Wd), rout = new Uint8Array(Wd);
  const cbuf = new Uint8Array(H), cout = new Uint8Array(H);
  const rq = new Int32Array(H + 1), cq = new Int32Array(Wd + 1);
  const gainB = new Int32Array(N), gainW = new Int32Array(N);
  const trailI = new Int32Array(N), trailV = new Uint8Array(N);
  let trailN = 0, trailing = false;
  let known = 0, lineSolves = 0, probes = 0, nodes = 0, aborted = false;

  function setCell(i, v) {
    const old = grid[i];
    if (old === v) return;
    if (old === U) { rowUnk[(i / Wd) | 0]--; colUnk[i % Wd]--; known++; }
    if (trailing && old === U) { trailI[trailN] = i; trailV[trailN] = v; trailN++; }
    grid[i] = v;
  }
  function undoTrail() {
    for (let k = trailN - 1; k >= 0; k--) {
      const i = trailI[k];
      grid[i] = U; rowUnk[(i / Wd) | 0]++; colUnk[i % Wd]++; known--;
    }
    trailN = 0;
  }
  function dirtyAll() {
    for (let y = 0; y < H; y++) rowDirty[y] = 1;
    for (let x = 0; x < Wd; x++) colDirty[x] = 1;
  }
  function propagate() {
    for (;;) {
      let a = 0, b = 0;
      for (let y = 0; y < H; y++) if (rowDirty[y]) { rowDirty[y] = 0; rq[a++] = y; }
      for (let x = 0; x < Wd; x++) if (colDirty[x]) { colDirty[x] = 0; cq[b++] = x; }
      if (!a && !b) break;
      for (let i = 0; i < a; i++) {
        const y = rq[i];
        for (let x = 0; x < Wd; x++) rbuf[x] = grid[y * Wd + x];
        lineSolves++;
        if (!solveLine(rbuf, Wd, rows[y], rout)) return 0;
        for (let x = 0; x < Wd; x++) if (rout[x] !== rbuf[x]) { setCell(y * Wd + x, rout[x]); colDirty[x] = 1; }
      }
      for (let i = 0; i < b; i++) {
        const x = cq[i];
        for (let y = 0; y < H; y++) cbuf[y] = grid[y * Wd + x];
        lineSolves++;
        if (!solveLine(cbuf, H, cols[x], cout)) return 0;
        for (let y = 0; y < H; y++) if (cout[y] !== cbuf[y]) { setCell(y * Wd + x, cout[y]); rowDirty[y] = 1; }
      }
    }
    return known === N ? 1 : 2;
  }

  const pQ = new Int32Array(N + 1), inQ = new Uint8Array(N);
  let qh = 0, qt = 0;
  function pQpush(i) { if (!inQ[i]) { inQ[i] = 1; pQ[qt] = i; qt = (qt + 1) % (N + 1); } }
  function pushLine(l) {
    if (l < H) { for (let x = 0; x < Wd; x++) { const j = l * Wd + x; if (grid[j] === U) pQpush(j); } }
    else { const x = l - H; for (let y = 0; y < H; y++) { const j = y * Wd + x; if (grid[j] === U) pQpush(j); } }
  }
  function pushCell(i) { pushLine((i / Wd) | 0); pushLine(H + (i % Wd)); }

  function probeCell(cell) {
    trailing = true;
    setCell(cell, B);
    rowDirty[(cell / Wd) | 0] = 1; colDirty[cell % Wd] = 1;
    let okB = propagate() !== 0, kB = known, nB = trailN;
    const bI = trailI.slice(0, nB), bV = trailV.slice(0, nB);
    undoTrail();
    setCell(cell, W);
    rowDirty[(cell / Wd) | 0] = 1; colDirty[cell % Wd] = 1;
    let okW = propagate() !== 0, kW = known, nW = trailN;
    const wI = trailI.slice(0, nW), wV = trailV.slice(0, nW);
    undoTrail();
    trailing = false;
    if (!okB && !okW) return 0;
    if (!okB || !okW) {
      const tI = okB ? bI : wI, tV = okB ? bV : wV;
      for (let k = 0; k < tI.length; k++) { setCell(tI[k], tV[k]); pushCell(tI[k]); }
      return 2;
    }
    gainB[cell] = kB; gainW[cell] = kW;
    // intersect (sort the smaller)
    let applied = false;
    const m = new Map();
    for (let k = 0; k < nB; k++) m.set(bI[k], bV[k]);
    for (let k = 0; k < nW; k++) {
      const v = m.get(wI[k]);
      if (v !== undefined && v === wV[k]) { setCell(wI[k], v); pushCell(wI[k]); applied = true; }
    }
    return applied ? 1 : 2;
  }

  function probeFixpoint() {
    let guard = 0;
    while (qh !== qt) {
      if (++guard > 2000000) return 2;
      const cell = pQ[qh]; inQ[cell] = 0; qh = (qh + 1) % (N + 1);
      if (grid[cell] !== U) continue;
      probes++;
      if (probes > maxProbes) { aborted = true; return 2; }
      const r = probeCell(cell);
      if (r === 0) return 0;
      if (r === 1) {
        dirtyAll();
        if (!propagate()) return 0;
      }
    }
    return known === N ? 1 : 2;
  }

  function chooseCell() {
    let best = -1, bestScore = -1;
    for (let i = 0; i < N; i++) {
      if (grid[i] !== U) continue;
      const a = gainB[i] < 0 ? 0 : gainB[i], b = gainW[i] < 0 ? 0 : gainW[i];
      const score = Math.min(a, b) + 1.85 * Math.log(1 + Math.abs(a - b));
      if (score > bestScore) { bestScore = score; best = i; }
    }
    return best;
  }

  function snap() { return { g: grid.slice(), r: rowUnk.slice(), c: colUnk.slice(), k: known }; }
  function rest(s) { grid.set(s.g); rowUnk.set(s.r); colUnk.set(s.c); known = s.k; }

  function dfs() {
    nodes++;
    const st = probeFixpoint();
    if (aborted || st === 0) return false;
    if (st === 1) return true;
    const cell = chooseCell();
    if (cell < 0) return known === N;
    const base = snap();
    const gb = gainB[cell], gw = gainW[cell];
    const vals = gw > gb ? [W, B] : [B, W];
    for (const v of vals) {
      rest(base);
      setCell(cell, v);
      rowDirty[(cell / Wd) | 0] = 1; colDirty[cell % Wd] = 1;
      if (propagate() === 0) continue;
      for (let i = 0; i < N; i++) if (base.g[i] === U && grid[i] !== U) pushCell(i);
      if (dfs()) return true;
      if (aborted) break;
    }
    rest(base);
    return false;
  }

  function solve() {
    dirtyAll();
    if (propagate() === 0) return { solved: false };
    if (known === N) return { solved: true };
    qh = qt = 0; inQ.fill(0);
    for (let i = 0; i < N; i++) if (grid[i] === U) pQpush(i);
    const ok = dfs();
    return { solved: ok, nodes, probes, lineSolves };
  }

  return { grid, solve, get stats() { return { nodes, probes, lineSolves, known }; } };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.h; y++) {
    let s = '';
    for (let x = 0; x < p.w; x++) s += grid[y * p.w + x] === 1 ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const size = Math.max(p.w, p.h);
  const budget = size <= 32 ? 20000 : size <= 52 ? 30000 : 60000;
  const eng = makeEngine(p, budget, (id.charCodeAt(1) * 7919 + p.w * 31 + p.h) >>> 0);
  eng.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, eng.grid));
}

// Dam engineering used by dam.html. Pure maths (no drawing), so tests/dam_bench.js can check it.
// Units: metres, seconds, kN, kPa. These are the standard hand methods, for learning - not for designing a real dam.
(function (root) {
const G = 9.81, GW = 9.81, GC = 23.5;                    // gravity; unit weight of water and concrete (kN/m3)
const H = 100, FSL = 92;                                 // dam height; full supply level = spillway lip
const W0 = 40, M = 1.2, S0 = .004, MANNING = .04;        // valley: half floor width, wall run/rise, river slope, roughness
const SPILL = { L: 40, C: 2.1 };
const ground = z => Math.max(0, (Math.abs(z) - W0) / M); // height of the valley wall at distance z from the river

// ---------- reservoir ----------
const volume = h => h <= 0 ? 0 : (W0 * h * h + M * h * h * h / 3) / S0;       // m3, V-shaped valley with a sloping bed
const lakeArea = h => (2 * W0 * h + M * h * h) / S0;
function levelFor(V) { let a = 0, b = 140; for (let i = 0; i < 40; i++) { const m = (a + b) / 2; volume(m) > V ? b = m : a = m; } return (a + b) / 2; }
const spillFlow = (h, blocked, L = SPILL.L) => (blocked ? .1 : 1) * SPILL.C * L * Math.pow(Math.max(0, h - FSL), 1.5);
const overtopFlow = (h, len) => 1.7 * len * Math.pow(Math.max(0, h - H), 1.5);

// ---------- rock under and beside the dam (friction angle, cohesion kPa) - typical ranges ----------
const ROCK = { good: { phi: 45, c: 500, name: 'Sound granite' }, fair: { phi: 38, c: 200, name: 'Jointed rock' }, weak: { phi: 26, c: 60, name: 'Weak clay seam' } };
const tan = d => Math.tan(d * Math.PI / 180);

// which load case, and the sliding safety required for it (USACE EM 1110-2-2100 table 3-2, critical structures)
const loadCase = s => (Math.abs(s.k) > 1e-3 || s.h > H) ? 'extreme' : s.h > FSL + 1 ? 'unusual' : 'usual';
const NEED_SLIDE = { usual: 2.0, unusual: 1.5, extreme: 1.1 };
const NEED_BASE = { usual: 1, unusual: .75, extreme: .01 };   // share of the base that must stay in compression (table 3-5)

// ---------- 1. concrete gravity dam, per metre of width ----------
const gravT = y => Math.max(8, .76 * (H - y));
// t = thickness at height y, mu = run/rise of the water face
const GRAV = { t: gravT, mu: 0 };
// the Fortress: found by tests/dam_design.js - 48 degree water face, steep back, spillway across most of the crest
const FORT = { mu: .9, md: .5, crest: 10, spill: 200, t: y => 10 + 1.4 * (H - y) };
// shape.top = where the concrete ends (default: the crest); shape.extra = weight sitting on top (kN/m), shape.extraX = its distance behind the upstream edge
function gravityAt(s, y, shape = GRAV) {
  const rock = y > 0 ? { phi: 45, c: 1500 } : ROCK[s.rock], top = shape.top || H;   // above the base: construction joints in the concrete
  let A = 0, Ax = 0, Ay = 0;
  for (let a = y; a < top - 1e-9; a += 1) { const t = shape.t(a + .5); A += t; Ax += t * (shape.mu * (a + .5 - y) + t / 2); Ay += t * (a + .5 - y); }
  let W = GC * A, Mx = GC * Ax, My = GC * Ay;
  if (shape.extra) { W += shape.extra; Mx += shape.extra * (shape.mu * (top - y) + shape.extraX); My += shape.extra * (top - y + 10); }
  const xw = Mx / W, yw = My / W, b = shape.t(y), d = Math.max(0, s.h - y);
  const face = Math.min(d, top - y), V = GW * shape.mu * (face * d - face * face / 2);   // water standing on the sloped face
  const xv = d > 0 ? shape.mu * face * (3 * d - 2 * face) / (3 * (2 * d - face)) : 0;    // ... and where its weight acts
  const P = .5 * GW * d * d, silt = y === 0 ? 12 : 0, Ps = .5 * .33 * 9 * silt * silt;
  // uplift: full head at the heel, zero at the toe; working drains 10 % back from the heel halve it there
  const pu = GW * d, xd = .1 * b, pd = s.drains ? .45 * pu : .9 * pu;
  const parts = [[0, xd, pu, pd], [xd, b - xd, pd, 0]]; let U = 0, UM = 0;
  for (const [x0, L, p0, p1] of parts) { const F = (p0 + p1) / 2 * L; U += F; UM += F * x0 + L * L * (p0 + 2 * p1) / 6; }
  const k = s.k, Pw = 7 / 12 * Math.abs(k) * GW * d * d, N = W + V - U, T = P + Ps + Math.abs(k) * W + Pw;     // Westergaard water push
  const FS = (rock.c * b + Math.max(0, N) * tan(rock.phi)) / Math.max(1, T);
  const Mr = W * (b - xw) + V * (b - xv), Mo = P * d / 3 + Ps * silt / 3 + Math.abs(k) * W * yw + Pw * .4 * d + (U * b - UM);
  const a = N > 0 ? (Mr - Mo) / N : 0;                             // where the total force crosses the base, from the toe
  const contact = a >= b / 3 ? 1 : Math.max(0, 3 * a / b);
  const ky = (rock.c * b + Math.max(0, N) * tan(rock.phi) - P - Ps) / (W + 7 / 12 * GW * d * d);
  return { y, b, d, W, V, U, P, Ps, Pw, N, T, FS, a, contact, ky, pu, pd, xd, sigma: N / b * (1 + Math.abs(6 * (b / 2 - a) / b)) / 1000 };
}
function gravity(s, shape = GRAV) {
  const lv = [0, 20, 40, 60, 80].filter(y => y < (shape.top || H) - 1).map(y => gravityAt(s, y, shape)), base = lv[0];
  const worst = lv.reduce((a, b) => b.FS < a.FS ? b : a), contact = Math.min(...lv.map(l => l.contact));
  return { levels: lv, base, FS: worst.FS, worstY: worst.y, contact, ky: Math.min(...lv.map(l => l.ky)),
    fail: worst.FS < 1 ? 'slide' : contact <= 0 ? 'overturn' : null };
}

const fortress = s => gravity(s, FORT);

// ---------- 6. Robot dam: concrete base to 80 m, 16 steel gates on top that rise to 106 m or sink into the base ----------
// Base from tests/robot_design.js: the leanest one that still meets the extreme rule (FS 1.26 > 1.1) on weak clay with broken
// drains at full lake, so it cannot slide before its controller has lowered the water. Gates: 13 m wide lift gates between 3 m piers.
const ROBOT = {
  top: 80, gateMax: 106, deck: 108, hMax: 104, floor: 70,          // base top, gates fully up, road deck, highest flood level, lowest flood drawdown
  mu: .65, md: .5, t: y => 15 + 1.15 * (80 - y), extra: 2100, extraX: 8,   // water-face slope, thickness, piers + gates + deck on top
  bays: 16, bay: 16, clear: 13, C: 1.9, speed: .5 / 60,             // gate travel 0.5 m per minute
  turbQ: 300, eta: .9, minHead: 50,                                   // three 100 m3/s Francis units
  outlet: { A: 32, Cd: .8, y: 8 },                                    // two 4 x 4 m bottom outlets
  battKWh: 20000, chargeKW: 5000, baseKW: 400, gateKN: 3000, friction: .02, hydEta: .75
};
const robot = s => gravity(s, ROBOT);
// the highest lake level that still meets a rule (sliding FS and share of the base pressed down)
function robotSafe(s, need, needC) { let lo = 0, hi = ROBOT.hMax; for (let i = 0; i < 24; i++) { const m = (lo + hi) / 2, r = robot({ ...s, h: m, k: 0 }); (r.FS >= need && r.contact >= needC) ? lo = m : hi = m; } return lo; }
const gateZ = i => -ROBOT.bays * ROBOT.bay / 2 + ROBOT.bay * (i + .5);
const gateFlow = (h, crest) => ROBOT.C * ROBOT.clear * Math.pow(Math.max(0, h - crest), 1.5);
const outletFlow = (h, open) => open * ROBOT.outlet.Cd * ROBOT.outlet.A * Math.sqrt(2 * G * Math.max(0, h - ROBOT.outlet.y));
const turbineMW = (Q, head) => ROBOT.eta * GW * Q * Math.max(0, head) / 1000;
// gate crests that let out Q at lake level h: middle gates open first, so the water falls into the river and not onto the valley walls
function gateCrests(h, Q) {
  const shape = i => 6 * (gateZ(i) / (ROBOT.bays * ROBOT.bay / 2)) ** 2, tot = c0 => { let q = 0; for (let i = 0; i < ROBOT.bays; i++) q += gateFlow(h, Math.max(ROBOT.top, c0 + shape(i))); return q; };
  const out = new Array(ROBOT.bays);
  if (Q <= 1 || h <= ROBOT.top) { const c = h < ROBOT.top - 2 ? ROBOT.top : Math.min(ROBOT.gateMax, Math.max(ROBOT.top, h + 2)); return out.fill(c); }
  let lo = ROBOT.top - 6, hi = h; for (let k = 0; k < 30; k++) { const m = (lo + hi) / 2; tot(m) > Q ? lo = m : hi = m; }
  for (let i = 0; i < ROBOT.bays; i++) out[i] = Math.min(ROBOT.gateMax, Math.max(ROBOT.top, hi + shape(i)));
  return out;
}

// ---------- storms: gamma-shaped flood wave. Fixed before any test: peak at 10 h, shape 3, rise starts 12 h after the forecast ----------
const STORM = { lead: 12 * 3600, tp: 10 * 3600, k: 3, base: 150, forecastBias: .8 };
const stormFlow = (t, peak) => { if (t <= 0) return STORM.base; const x = t / STORM.tp; return STORM.base + (peak - STORM.base) * Math.pow(x * Math.exp(1 - x), STORM.k); };

// ---------- the robot's decision: how much water to let out now ----------
// o: { V, h, target, hMax, floor, Qsafe, Qmin, inflow(t) (expected inflow t s from now), cap(h) (most it can let out at level h), horizon }
// Rules (as real flood-control dams work): keep the lake at its target; when a flood bigger than the village's safe flow is forecast,
// let water out ahead of it, no faster than the safe flow, down to the flood floor (forecasts are often low, so it makes all the room it can); during the flood let out no more than the safe flow while there is room; if the room will not be
// enough, let out the smallest steady flow that keeps the lake under its limit, and never more than is coming in.
// release for one moment: R = the steady flood release from the plan, hp = the level to hold or prepare to, dt = time step
function robotRule(o, h, V, f, R, hp, dt) {
  const track = Math.max(o.Qmin, Math.min(o.Qsafe, f + (V - volume(hp)) / (4 * 3600)));
  const q = f > o.Qsafe ? Math.max(o.Qsafe, Math.min(R, f)) : track;
  return Math.max(0, Math.min(q, o.cap(h), Math.max(0, V - volume(Math.min(hp, o.floor))) / dt + f));
}
function robotRelease(o) {
  const dtp = 600, N = Math.ceil(o.horizon / dtp);
  let Vex = 0, Fmax = 0; for (let i = 0; i < N; i++) { const f = o.inflow(i * dtp); Fmax = Math.max(Fmax, f); Vex += Math.max(0, f - o.Qsafe) * dtp; }
  const hp = Fmax > o.Qsafe ? Math.min(o.target, o.floor) : o.target;
  const rule = (h, V, f, R) => robotRule(o, h, V, f, R, hp, dtp);
  const peakLevel = R => { let V = o.V, h = o.h, top = h; for (let i = 0; i < N; i++) { const f = o.inflow(i * dtp), dV = (f - rule(h, V, f, R)) * dtp; V += dV; h += dV / lakeArea(Math.max(1, h)); top = Math.max(top, h); } return top; };
  let R = o.Qsafe;
  if (Fmax > o.Qsafe && peakLevel(o.Qsafe) > o.hMax - .2) { let lo = o.Qsafe, hi = Math.max(o.Qsafe, Fmax); for (let k = 0; k < 16; k++) { const m = (lo + hi) / 2; peakLevel(m) > o.hMax - .2 ? lo = m : hi = m; } R = hi; }
  return { release: rule(o.h, o.V, o.inflow(0), R), cap: R, prepLevel: hp, floodVolume: Vex, peakIn: Fmax };
}

// ---------- 2. thin arch dam: horizontal rings + the rock wedge that holds each end ----------
const THETA = 55 * Math.PI / 180, JOINT = 25 * Math.PI / 180;        // half the central angle; rock joint under the abutment
const archT = y => 5 + 15 * (1 - y / H), archR = y => (W0 + M * y) / Math.sin(THETA);
const WEDGE = { area: 14000, weight: 9e6 };                          // sliding surface (m2) and weight (kN) of the abutment wedge
function arch(s) {
  const d = Math.max(0, s.h), k = Math.abs(s.k), rings = []; let thrust = 0;
  for (let y = 0; y < H; y += 5) {
    const z = Math.max(0, d - (y + 2.5)), p = z > 0 ? GW * z + 7 / 8 * k * GW * Math.sqrt(d * z) : 0, t = archT(y + 2.5), R = archR(y + 2.5);
    const sigma = (p + k * GC * t) * (R + t / 2) / t / 1000;          // thin ring formula, MPa
    thrust += p * (R + t / 2) * 5; rings.push({ y: y + 2.5, p, t, R, sigma });
  }
  const sigma = Math.max(...rings.map(r => r.sigma)), rock = ROCK[s.rock];
  const U = GW * Math.min(d, H) * (s.drains ? .2 : .5) * WEDGE.area;   // water in the rock joint pushes the wedge out
  const S = thrust * Math.sin(THETA + JOINT) + k * WEDGE.weight, N = thrust * Math.cos(THETA + JOINT) + WEDGE.weight - U;
  const resist = rock.c * WEDGE.area + Math.max(0, N) * tan(rock.phi), FSab = resist / Math.max(1, S);
  const FSc = 30 / Math.max(.01, sigma);
  const ky = (resist - thrust * Math.sin(THETA + JOINT)) / (WEDGE.weight + .4 * thrust);
  return { rings, sigma, FSc, thrust, FSab, U, S, N, ky, fail: FSab < 1 ? 'abutment' : FSc < 1 ? 'crush' : null };
}

// ---------- 3. buttress dam (sloping slab on thin walls), one 15 m bay ----------
const BUT = { space: 15, tw: 3, clear: 12 };
const butB = y => 1.35 * (H - y) + 6, slabT = y => 1 + 2 * (1 - y / H);
function buttress(s) {
  const rock = ROCK[s.rock], poor = s.poor ? .4 : 1, k = Math.abs(s.k), d = Math.max(0, s.h);
  let Ww = 0, Mx = 0, My = 0, Ws = 0, Msx = 0;
  for (let y = 0; y < H; y++) { const b = butB(y + .5), w = GC * b * BUT.tw, ws = GC * slabT(y + .5) * BUT.space * Math.SQRT2; Ww += w; Mx += w * (y + .5 + b / 2); My += w * (y + .5); Ws += ws; Msx += ws * (y + .5); }
  const W = Ww + Ws, b = butB(0), xw = (Mx + Msx) / W;
  const P = .5 * GW * d * d * BUT.space, V = P;                        // 45 degree face: the water's weight equals its push
  const U = .5 * GW * d * b * BUT.tw * (s.drains ? 1 : 1.8);           // water only gets under the narrow footings
  const Pw = .5 * 7 / 12 * k * GW * d * d * BUT.space, N = W + V - U, T = P + k * W + Pw;
  const FS = (rock.c * b * BUT.tw * poor + Math.max(0, N) * tan(rock.phi)) / Math.max(1, T);
  const Mr = W * (b - xw) + V * (b - d / 3), Mo = P * d / 3 + k * W * 33 + Pw * .4 * d + U * (2 * b / 3), a = N > 0 ? (Mr - Mo) / N : 0;
  // slab spanning between buttresses, reinforced concrete
  const ts = slabT(0), Msl = GW * d * BUT.clear * BUT.clear / 8, Mu = .012 * ts * 400000 * .9 * (ts - .2) * poor, FSslab = Mu / Math.max(1, Msl);
  // sideways shaking bends the thin walls; struts between them share the load
  const lat = k * Ww * (My / Ww) / (b * BUT.tw * BUT.tw / 6) * (s.struts ? .15 : 1), FSlat = 3000 * poor / Math.max(1, lat);
  const ky = (rock.c * b * BUT.tw * poor + Math.max(0, N) * tan(rock.phi) - P) / (W + .5 * 7 / 12 * GW * d * d * BUT.space);
  return { b, W, V, U, P, N, T, FS, a, contact: a >= b / 3 ? 1 : Math.max(0, 3 * a / b), FSslab, FSlat, ky,
    fail: FS < 1 ? 'slide' : FSslab < 1 ? 'slab' : FSlat < .67 ? 'buttress' : null };
}

// ---------- 4. rockfill embankment with a clay core: seepage line + Bishop slip circles ----------
const EMB = { crest: 10, up: 3, down: 2.5 };
const XC0 = EMB.up * H, XC1 = XC0 + EMB.crest, XT = XC1 + EMB.down * H, XM = (XC0 + XC1) / 2;
const embTop = x => x <= 0 || x >= XT ? 0 : x < XC0 ? x / EMB.up : x <= XC1 ? H : H - (x - XC1) / EMB.down;
const coreHalf = y => 5 + .15 * (H - y);
function phreatic(x, h, drains) {                                       // water table inside the dam
  const a = XM - coreHalf(.7 * h), b = XM + coreHalf(.2 * h), hd = drains ? .12 * h : .72 * h;
  if (x <= a) return h;
  if (x <= b) return h + (hd - h) * (x - a) / (b - a);
  return drains ? Math.max(0, hd * (1 - (x - b) / 30)) : hd * Math.max(0, 1 - (x - b) / (XT - b));
}
const SOIL = { shell: { g: 21, c: 0, phi: 40 }, core: { g: 20, c: 25, phi: 24 }, good: null, fair: { g: 20, c: 0, phi: 32 }, weak: { g: 19, c: 10, phi: 18 } };
const SEAM = { good: 0, fair: -10, weak: -15 };                          // depth of the soft layer under the dam
// factor of safety of one circle (Bishop's simplified method)
function bishop(c, k, ctx) {
  const { top, soil, u } = ctx, n = 30, slices = [], dx = (c.x1 - c.x0) / n;
  for (let i = 0; i < n; i++) {
    const x = c.x0 + (i + .5) * dx, yb = c.yc - Math.sqrt(Math.max(0, c.R * c.R - (x - c.xc) ** 2)), yt = top(x), h = yt - yb;
    if (h <= 0) continue;
    const mat = soil(x, yb), W = mat.g * h * dx, sin = (c.xc - x) / c.R;
    slices.push({ W, sin, cos: Math.sqrt(1 - sin * sin), c: mat.c, tan: tan(mat.phi), u: u(x, yb), ym: (yt + yb) / 2, dx });
  }
  let F = 1.5, drive = 0; for (const s of slices) drive += s.W * s.sin + Math.abs(k) * s.W * (c.yc - s.ym) / c.R;
  if (drive <= 0 || slices.length < 5) return 99;
  for (let it = 0; it < 25; it++) {
    let r = 0; for (const s of slices) r += (s.c * s.dx + Math.max(0, s.W - s.u * s.dx) * s.tan) / Math.max(.2, s.cos + s.sin * s.tan / F);
    const nf = r / drive; if (Math.abs(nf - F) < 1e-4) return nf; F = nf;
  }
  return F;
}
// circle through two surface points, bulging "depth" times the chord below it
function circle(x0, y0, x1, y1, depth) {
  const mx = (x0 + x1) / 2, my = (y0 + y1) / 2, L = Math.hypot(x1 - x0, y1 - y0), s = depth * L, R = (L * L / 4 + s * s) / (2 * s);
  const nx = -(y1 - y0) / L, ny = (x1 - x0) / L;                           // unit normal pointing up and out of the slope
  return { x0, x1, xc: mx + nx * (R - s), yc: my + ny * (R - s), R };
}
function embankment(s) {
  const floor = SEAM[s.rock], ctx = {
    top: embTop,
    soil: (x, y) => y < 0 && SOIL[s.rock] ? SOIL[s.rock] : Math.abs(x - XM) < coreHalf(y) ? SOIL.core : SOIL.shell,
    u: (x, y) => GW * Math.max(0, phreatic(x, s.h, s.drains) - y)
  };
  let best = null;
  for (let i = 0; i < 9; i++) for (let j = 0; j < 9; j++) for (const depth of [.06, .1, .15, .2, .27]) {
    const x0 = XC0 + i * 22, x1 = XC1 + 70 + j * 27;
    if (x1 - x0 < 40) continue;
    const c = circle(x0, embTop(x0), x1, embTop(x1), depth);
    if (c.xc - c.R > x0 + 1 || c.xc + c.R < x1 - 1 || c.yc - c.R < floor - .5) continue;
    if (c.xc >= c.x0 && c.xc <= c.x1 && c.yc - c.R < floor - .5) continue;
    const F = bishop(c, s.k, ctx); if (!best || F < best.F) best = { ...c, F };
  }
  // yield acceleration of the critical circle (shaking harder than this makes it creep)
  let a = 0, b = 1; for (let i = 0; i < 14; i++) { const m = (a + b) / 2; bishop(best, m, ctx) > 1 ? a = m : b = m; }
  return { circle: best, FS: best.F, ky: a, freeboard: H - s.h, fail: best.F < 1 ? 'slip' : null };
}

// ---------- breach of an earth dam: Froehlich (1995) regressions (V m3, depth m) ----------
const froehlich = (V, hb, overtopping) => ({
  peak: .607 * Math.pow(V, .295) * Math.pow(hb, 1.24),                              // m3/s
  width: .1803 * (overtopping ? 1.4 : 1) * Math.pow(V, .32) * Math.pow(hb, .19),    // average width, m
  time: .00254 * Math.pow(V, .53) * Math.pow(hb, -.9) * 3600                        // formation time, s
});
// the breach cuts down and widens during the formation time; water pours through it like over a weir
function breachShape(br, t) {
  const p = Math.min(1, t / br.time), zb = H * (1 - p), bottom = Math.max(8, Math.min(2 * W0, br.width - H) * p);
  return { p, zb, bottom };
}
const breachFlow = (h, shape) => { const d = Math.max(0, h - shape.zb); return 1.7 * shape.bottom * d ** 1.5 + 1.35 * d ** 2.5; };
// a concrete dam that fails goes all at once: Ritter's dam-break discharge through the gap
const ritterFlow = (h, width) => 8 / 27 * Math.sqrt(G) * width * Math.pow(Math.max(0, h), 1.5);

// ---------- flood wave down the valley: 1-D shallow water in the V-shaped channel (HLL) ----------
// steady flow that runs at depth d in the valley (Manning; the 1-D model settles to this within about 1 %)
const normalFlow = d => { const A = 2 * W0 * d + M * d * d, R = A / (2 * W0 + 2 * d * Math.sqrt(1 + M * M)); return A * Math.pow(R, 2 / 3) * Math.sqrt(S0) / MANNING; };
const areaOf = d => 2 * W0 * d + M * d * d, widthOf = d => 2 * W0 + 2 * M * d, depthOf = A => (-2 * W0 + Math.sqrt(4 * W0 * W0 + 4 * M * Math.max(0, A))) / (2 * M);
const press = d => G * (W0 * d * d + M * d * d * d / 3);
function makeRiver(n, dx, d0 = .9) {
  const A = new Float64Array(n).fill(areaOf(d0)), u0 = Math.pow(d0, 2 / 3) * Math.sqrt(S0) / MANNING;
  const Q = new Float64Array(n).fill(areaOf(d0) * u0), F = new Float64Array(2 * n + 2);
  const flux = (al, ql, ar, qr, o) => {
    const dl = depthOf(al), dr = depthOf(ar), ul = al > 1e-3 ? ql / al : 0, ur = ar > 1e-3 ? qr / ar : 0;
    const cl = Math.sqrt(G * al / widthOf(dl)), cr = Math.sqrt(G * ar / widthOf(dr));
    const sl = Math.min(ul - cl, ur - cr), sr = Math.max(ul + cl, ur + cr), fl0 = ql, fl1 = ql * ul + press(dl), fr0 = qr, fr1 = qr * ur + press(dr);
    if (sl >= 0) { F[o] = fl0; F[o + 1] = fl1; } else if (sr <= 0) { F[o] = fr0; F[o + 1] = fr1; }
    else { F[o] = (sr * fl0 - sl * fr0 + sl * sr * (ar - al)) / (sr - sl); F[o + 1] = (sr * fl1 - sl * fr1 + sl * sr * (qr - ql)) / (sr - sl); }
  };
  function step(T, qin) {
    let left = T, guard = 0;
    while (left > 1e-6 && guard++ < 600) {
      let vmax = 1; for (let i = 0; i < n; i++) { const d = depthOf(A[i]); vmax = Math.max(vmax, Math.abs(Q[i] / Math.max(1e-3, A[i])) + Math.sqrt(G * A[i] / widthOf(d))); }
      let lo = 0, hi = 150; for (let i = 0; i < 30; i++) { const m = (lo + hi) / 2, a = areaOf(m); a * a * a * G / widthOf(m) > qin * qin ? hi = m : lo = m; }
      const dc = hi;   // water enters at the dam toe no faster than the critical speed
      const ag = Math.max(A[0], areaOf(dc)), dt = Math.min(left, .45 * dx / Math.max(vmax, qin / ag));
      F[0] = qin; F[1] = qin * qin / ag + press(depthOf(ag));
      for (let i = 1; i < n; i++) flux(A[i - 1], Q[i - 1], A[i], Q[i], 2 * i);
      flux(A[n - 1], Q[n - 1], A[n - 1], Q[n - 1], 2 * n);
      const r = dt / dx;
      for (let i = 0; i < n; i++) {
        A[i] = Math.max(1e-3, A[i] - r * (F[2 * i + 2] - F[2 * i])); Q[i] -= r * (F[2 * i + 3] - F[2 * i + 1]);
        const d = depthOf(A[i]);
        if (d < .05) { Q[i] = 0; continue; }
        Q[i] += dt * G * A[i] * S0;                                    // slope pushes the water on ...
        const R = A[i] / (2 * W0 + 2 * d * Math.sqrt(1 + M * M)), u = Q[i] / A[i];
        Q[i] /= 1 + dt * G * MANNING * MANNING * Math.abs(u) / Math.pow(R, 4 / 3);   // ... and the bed drags it
      }
      left -= dt;
    }
  }
  return { n, dx, A, Q, step, depth: i => depthOf(A[i]), speed: i => Q[i] / Math.max(1e-3, A[i]) };
}

const api = { ROBOT, robot, robotSafe, gateZ, gateFlow, outletFlow, turbineMW, gateCrests, STORM, stormFlow, robotRule, robotRelease, FORT, fortress, G, GW, GC, H, FSL, W0, M, S0, SPILL, ground, volume, lakeArea, levelFor, spillFlow, overtopFlow, ROCK, loadCase, NEED_SLIDE, NEED_BASE,
  gravT, gravity, gravityAt, THETA, archT, archR, arch, BUT, butB, slabT, buttress, EMB, XC0, XC1, XT, XM, embTop, coreHalf, phreatic, SEAM, bishop, circle, embankment,
  froehlich, breachShape, breachFlow, ritterFlow, normalFlow, areaOf, widthOf, depthOf, makeRiver };
if (typeof module !== 'undefined') module.exports = api; else root.DAM = api;
})(this);

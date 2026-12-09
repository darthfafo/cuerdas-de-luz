// Batería virtual: siete piezas en el espacio 3D, golpes de arriba hacia abajo y sonidos sintetizados.
// No usa archivos de audio: cada golpe se arma con osciladores y ruido (Web Audio).

// x, y: lugar en la pantalla (fracción); r: radio (fracción del lado corto); tilt: cuánto mira el parche
// hacia la cámara (0 = acostado, 90° = de frente, como el bombo). La imagen está espejada: lo que está a tu
// izquierda queda a la izquierda de la pantalla, como si te miraras en un espejo sentado frente al kit.
export const KIT = [
  { id: "hihat", name: "Hi-hat", key: "1", x: 0.14, y: 0.5, r: 0.075, tilt: 34, cymbal: true, hue: 48 },
  { id: "snare", name: "Redoblante", key: "2", x: 0.29, y: 0.72, r: 0.08, tilt: 48, hue: 0 },
  { id: "tom1", name: "Tom 1", key: "3", x: 0.42, y: 0.5, r: 0.065, tilt: 44, hue: 210 },
  { id: "tom2", name: "Tom 2", key: "4", x: 0.58, y: 0.5, r: 0.07, tilt: 44, hue: 265 },
  { id: "crash", name: "Platillo", key: "5", x: 0.85, y: 0.32, r: 0.1, tilt: 38, cymbal: true, hue: 40 },
  { id: "floor", name: "Tom de piso", key: "6", x: 0.72, y: 0.72, r: 0.085, tilt: 48, hue: 160 },
  { id: "kick", name: "Bombo", key: "7", x: 0.5, y: 0.86, r: 0.095, tilt: 86, hue: 330 },
];

const RING = 28;                   // puntos del contorno de cada pieza
const MIN_SPEED = 2.6;             // velocidad hacia abajo mínima, en tamaños de mano por segundo
const PAD_COOLDOWN = 90;           // ms entre dos golpes de la misma mano a la misma pieza
const HAND_COOLDOWN = 120;         // ms entre dos golpes de la misma mano (evita que un golpe suene en dos piezas vecinas)

const v3 = (x, y, z) => ({ x, y, z });
const add = (a, b, k = 1) => v3(a.x + b.x * k, a.y + b.y * k, a.z + b.z * k);

function pointInPoly(p, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    if ((a.y > p.y) !== (b.y > p.y) && p.x < ((b.x - a.x) * (p.y - a.y)) / (b.y - a.y) + a.x) inside = !inside;
  }
  return inside;
}
function crossesPoly(p0, p1, poly) {
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    const d = (p1.x - p0.x) * (b.y - a.y) - (p1.y - p0.y) * (b.x - a.x);
    if (Math.abs(d) < 1e-9) continue;
    const t = ((a.x - p0.x) * (b.y - a.y) - (a.y - p0.y) * (b.x - a.x)) / d;
    const u = ((a.x - p0.x) * (p1.y - p0.y) - (a.y - p0.y) * (p1.x - p0.x)) / d;
    if (t >= 0 && t <= 1 && u >= 0 && u <= 1) return true;
  }
  return false;
}

export function createDrums({ space, getAudio }) {
  const pads = KIT.map((k) => ({ ...k, hit: 0, ripple: 0, wobble: 0, last: {}, center: null, n: null, u: null, w: null, rM: 0, poly: [] }));
  let W = 1, H = 1, z = 0.55;
  const lastByHand = {};

  // Cada pieza es un disco en 3D a la profundidad del kit, inclinado hacia la cámara.
  function layout(w, h, kitZ = z) {
    W = w; H = h; z = kitZ;
    const f = space.focal();
    for (const p of pads) {
      const t = (p.tilt * Math.PI) / 180;
      p.center = space.unproject(p.x * W, p.y * H, z);
      p.rM = (p.r * Math.min(W, H) * z) / f;
      p.n = v3(0, -Math.cos(t), -Math.sin(t));  // normal: hacia arriba, girada hacia la cámara
      p.u = v3(1, 0, 0);                         // ejes del disco
      p.w = v3(0, -Math.sin(t), Math.cos(t));
      p.poly = ring(p, 0).map((q) => space.projectCam(q)); // contorno en pantalla, para detectar golpes
    }
  }
  const ring = (p, drop, scale = 1, n = RING) => {
    const out = [];
    for (let i = 0; i < n; i++) {
      const a = (i / n) * Math.PI * 2, r = p.rM * scale;
      out.push(add(add(add(p.center, p.u, Math.cos(a) * r), p.w, Math.sin(a) * r), p.n, -drop));
    }
    return out;
  };

  // ── Golpes ──
  // p0 → p1: movimiento de un punto de la mano entre dos cuadros (px). size: tamaño de la mano (px).
  // Cuenta si baja rápido y entra a una pieza (o la atraviesa). Devuelve la pieza golpeada o null.
  function strike(hand, p0, p1, dtMs, size) {
    if (!p0 || !p1 || dtMs <= 0) return null;
    const vy = ((p1.y - p0.y) / Math.max(size, 20)) / (dtMs / 1000); // tamaños de mano por segundo
    const vx = ((p1.x - p0.x) / Math.max(size, 20)) / (dtMs / 1000);
    if (vy < MIN_SPEED || vy < Math.abs(vx) * 0.6) return null;
    const now = performance.now();
    if (now - (lastByHand[hand] || 0) < HAND_COOLDOWN) return null;
    let best = null;
    for (const p of pads) {
      if (now - (p.last[hand] || 0) < PAD_COOLDOWN) continue;
      const enters = pointInPoly(p1, p.poly) && !pointInPoly(p0, p.poly);
      if (!enters && !crossesPoly(p0, p1, p.poly)) continue;
      if (!best || p.y < best.y) best = p; // si atraviesa dos, suena la de más arriba
    }
    if (!best) return null;
    best.last[hand] = now; lastByHand[hand] = now;
    play(best, Math.min(1, 0.35 + (vy - MIN_SPEED) / 14));
    return best;
  }
  function hitAt(point, vel = 0.8) {
    const p = [...pads].reverse().find((q) => pointInPoly(point, q.poly));
    if (p) play(p, vel);
    return p || null;
  }
  const byKey = (k) => pads.find((p) => p.key === k);

  function play(p, vel) {
    p.hit = 1; p.ripple = 0.01; p.wobble = vel;
    const a = getAudio();
    if (a) synth[p.id](a.ctx, a.out, vel, (p.x * 2 - 1) * 0.6);
  }

  // ── Dibujo ──
  function draw(ctx, k, labelsAlpha = 0) {
    for (const p of [...pads].sort((a, b) => a.y - b.y)) {
      p.hit *= Math.pow(0.86, k);
      if (p.ripple) p.ripple = p.ripple > 1 ? 0 : p.ripple + 0.04 * k;
      p.wobble *= Math.pow(0.95, k);
      const wob = p.cymbal ? Math.sin(performance.now() / 45) * p.wobble * 0.18 : 0;
      const scale = 1 + p.hit * (p.cymbal ? 0.03 : 0.05);
      // un platillo golpeado se mece: se inclina un poco hacia adelante y atrás
      const tilted = wob ? { ...p, w: add(p.w, p.n, wob), n: add(p.n, p.w, -wob) } : p;
      const top = ring(tilted, 0, scale).map((q) => space.project(q));
      const light = 1 + p.hit * 0.8;
      ctx.save();
      if (!p.cymbal) {
        // casco del tambor: el aro de abajo y los costados
        const bottom = ring(tilted, p.rM * (p.id === "kick" ? 0.9 : 0.7), scale).map((q) => space.project(q));
        ctx.beginPath();
        bottom.forEach((q, i) => (i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y)));
        ctx.closePath();
        ctx.fillStyle = `hsla(${p.hue},70%,${22 * light}%,0.55)`; ctx.fill();
        ctx.beginPath();
        for (let i = 0; i < RING; i++) {
          const a = top[i], b = top[(i + 1) % RING], c = bottom[(i + 1) % RING], d = bottom[i];
          ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.lineTo(c.x, c.y); ctx.lineTo(d.x, d.y); ctx.closePath();
        }
        ctx.fillStyle = `hsla(${p.hue},75%,${30 * light}%,0.5)`; ctx.fill();
      }
      // parche o platillo
      const c = space.project(tilted.center), R = Math.max(...top.map((q) => Math.hypot(q.x - c.x, q.y - c.y)));
      const g = ctx.createRadialGradient(c.x - R * 0.25, c.y - R * 0.3, R * 0.05, c.x, c.y, R);
      if (p.cymbal) {
        g.addColorStop(0, `hsla(${p.hue},90%,${70 * light}%,0.85)`);
        g.addColorStop(0.55, `hsla(${p.hue},80%,${44 * light}%,0.72)`);
        g.addColorStop(1, `hsla(${p.hue - 10},80%,${30 * light}%,0.75)`);
      } else {
        g.addColorStop(0, `rgba(255,255,255,${0.55 + 0.35 * p.hit})`);
        g.addColorStop(1, `rgba(220,225,235,${0.28 + 0.3 * p.hit})`);
      }
      ctx.beginPath();
      top.forEach((q, i) => (i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y)));
      ctx.closePath();
      ctx.fillStyle = g; ctx.fill();
      ctx.lineWidth = p.cymbal ? 1 : 2.5;
      ctx.strokeStyle = p.cymbal ? `hsla(${p.hue},90%,85%,0.7)` : `hsla(${p.hue},85%,${55 * light}%,0.95)`;
      ctx.stroke();
      if (p.cymbal) { // surcos del platillo
        ctx.strokeStyle = `hsla(${p.hue},60%,30%,0.35)`; ctx.lineWidth = 0.6;
        for (const s of [0.35, 0.6, 0.85]) {
          const r = ring(tilted, 0, scale * s).map((q) => space.project(q));
          ctx.beginPath(); r.forEach((q, i) => (i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y))); ctx.closePath(); ctx.stroke();
        }
      }
      // onda del golpe y brillo
      if (p.ripple) {
        const r = ring(tilted, 0, scale * p.ripple).map((q) => space.project(q));
        ctx.globalCompositeOperation = "lighter";
        ctx.beginPath(); r.forEach((q, i) => (i ? ctx.lineTo(q.x, q.y) : ctx.moveTo(q.x, q.y))); ctx.closePath();
        ctx.strokeStyle = `hsla(${p.hue},100%,80%,${1 - p.ripple})`; ctx.lineWidth = 2; ctx.stroke();
      }
      if (p.hit > 0.05) {
        ctx.globalCompositeOperation = "lighter";
        const hg = ctx.createRadialGradient(c.x, c.y, 0, c.x, c.y, R * 1.6);
        hg.addColorStop(0, `hsla(${p.hue},100%,70%,${0.45 * p.hit})`); hg.addColorStop(1, `hsla(${p.hue},100%,60%,0)`);
        ctx.fillStyle = hg; ctx.beginPath(); ctx.arc(c.x, c.y, R * 1.6, 0, Math.PI * 2); ctx.fill();
      }
      if (labelsAlpha > 0.01) {
        ctx.globalCompositeOperation = "source-over";
        ctx.font = "500 12px ui-sans-serif, -apple-system, system-ui, sans-serif"; ctx.textAlign = "center";
        ctx.shadowColor = "rgba(0,0,0,.8)"; ctx.shadowBlur = 6;
        ctx.fillStyle = `rgba(255,255,255,${0.85 * labelsAlpha})`;
        ctx.fillText(`${p.name} · ${p.key}`, c.x, c.y + R + 16);
      }
      ctx.restore();
    }
  }

  return { pads, layout, strike, hitAt, byKey, play, draw, get z() { return z; } };
}

// ── Sonidos ──
// ctx: AudioContext; out: nodo de salida; v: fuerza (0–1); pan: −1 izquierda … 1 derecha.
function env(ctx, out, pan, peak, decay, at = 0) {
  const g = ctx.createGain(), t = ctx.currentTime + at;
  g.gain.setValueAtTime(0.0001, t);
  g.gain.exponentialRampToValueAtTime(Math.max(0.0002, peak), t + 0.003);
  g.gain.exponentialRampToValueAtTime(0.0001, t + decay);
  if (ctx.createStereoPanner) { const p = ctx.createStereoPanner(); p.pan.value = pan; g.connect(p); p.connect(out); } else g.connect(out);
  return { g, t };
}
let noiseBuf = null;
function noise(ctx, dur) {
  if (!noiseBuf || noiseBuf.sampleRate !== ctx.sampleRate) {
    noiseBuf = ctx.createBuffer(1, ctx.sampleRate * 2, ctx.sampleRate);
    const d = noiseBuf.getChannelData(0);
    for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
  }
  const s = ctx.createBufferSource(); s.buffer = noiseBuf;
  s.start(ctx.currentTime, Math.random() * 1.5, dur + 0.05);
  return s;
}
const filter = (ctx, type, freq, q = 0.7) => { const f = ctx.createBiquadFilter(); f.type = type; f.frequency.value = freq; f.Q.value = q; return f; };
function sweep(ctx, out, pan, from, to, time, vol, decay, type = "sine") {
  const o = ctx.createOscillator(), { g, t } = env(ctx, out, pan, vol, decay);
  o.type = type; o.frequency.setValueAtTime(from, t); o.frequency.exponentialRampToValueAtTime(to, t + time);
  o.connect(g); o.start(t); o.stop(t + decay + 0.05);
}
// metal: seis osciladores cuadrados desafinados entre sí, como en las cajas de ritmo clásicas
function metal(ctx, out, pan, vol, decay, hp) {
  const { g, t } = env(ctx, out, pan, vol, decay);
  const f = filter(ctx, "highpass", hp); f.connect(g);
  for (const r of [2, 3, 4.16, 5.43, 6.79, 8.21]) {
    const o = ctx.createOscillator(); o.type = "square"; o.frequency.value = 40 * r * 2.2;
    o.connect(f); o.start(t); o.stop(t + decay + 0.05);
  }
  const n = noise(ctx, decay), nf = filter(ctx, "highpass", hp * 1.2); n.connect(nf); nf.connect(g);
}
const synth = {
  kick(ctx, out, v, pan) {
    sweep(ctx, out, pan, 150, 45, 0.12, 0.95 * v, 0.42);
    const n = noise(ctx, 0.02), { g } = env(ctx, out, pan, 0.25 * v, 0.02), f = filter(ctx, "highpass", 3000);
    n.connect(f); f.connect(g);
  },
  snare(ctx, out, v, pan) {
    sweep(ctx, out, pan, 230, 170, 0.05, 0.35 * v, 0.12, "triangle");
    const n = noise(ctx, 0.22), { g } = env(ctx, out, pan, 0.6 * v, 0.2);
    const hp = filter(ctx, "highpass", 1400), bp = filter(ctx, "bandpass", 3500, 0.6);
    n.connect(hp); hp.connect(bp); bp.connect(g);
  },
  hihat(ctx, out, v, pan) { metal(ctx, out, pan, 0.22 * v, 0.07, 7000); },
  crash(ctx, out, v, pan) { metal(ctx, out, pan, 0.28 * v, 1.7, 4500); },
  tom1(ctx, out, v, pan) { sweep(ctx, out, pan, 330, 200, 0.12, 0.7 * v, 0.45); },
  tom2(ctx, out, v, pan) { sweep(ctx, out, pan, 260, 150, 0.12, 0.72 * v, 0.5); },
  floor(ctx, out, v, pan) { sweep(ctx, out, pan, 180, 95, 0.14, 0.8 * v, 0.65); },
};

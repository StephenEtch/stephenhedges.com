// Stephen Hedges portfolio.
// The page is one endless dark canvas you can drag around. Each show has its own spot on it, with its photos
// scattered around that spot in new places and sizes on every visit. The photos are hidden: a field of
// particles drifts over everything like slow water, and a photo only shows through where particles gather.
// Particles lean toward the mouse, so moving it uncovers what is underneath. Choosing a show slides the
// canvas to that show; some particles settle onto its line model and others pool over its photos.
// data/index.json lists the shows; data/<id>.json holds each model: its layers (colour, venue flag,
// line count) and every line end as base64 16-bit x,y,z in 5 cm units, y up, audience toward +z.

const $ = (id) => document.getElementById(id);
const UNIT = 20;              // stored integers per metre
const reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
const NP = window.innerWidth > 860 ? 52000 : 22000;          // particles
const GUST = 150;   /* px a second: how hard the current takes a grain the moment it lets go of a drawing */
const LEAD = 0.4;                // share of a model's particles that set off for it early, while the view is still travelling
const STRANDS = 28, THRUST = 560, ARC = 0.5, WEAVE = 0.35;   // how particles fly to a model or to the photos: strands that share a path, the push, how far the path bends, how much it weaves
const ONLINE_SIZE = 0.5, ONLINE_GAIN = 0.75;   // particles resting on a model: how big and how bright, against a free particle at middle depth
const SPEED = 0.5;              // how fast the drifting particles travel along the flow; 1 = the earlier speed
const SMOKE_GAIN = 1.3;   /* the wisps leave gaps, so what is left is lit a little more to keep the same overall weight */
const GAS = 0.13;               // strength of the soft glow under the particles; 0 = none, 0.95 = the first, heavy version
const CLOUD_F = 1.45;            // how many cloud ribbons the landscape carries
const SWARP = 0.07, SBLUR = 0.012, SDENS = 24, SFLOOR = 0.02, STILE = 820;   /* smoke: how far the edges curl (share of screen height), how much it is softened, how quickly it thickens, how thick the particles must lie before any smoke shows, and the size in px of one repeat of its texture */
const GLO = 0.012, GHI = 0.075;   // how thick the particles must lie for the gas to start to glow, and to glow fully
const gasNow = [0.13, 0.12, 0.46, 0.55, 0.7, 0.95], gasTo = [0.13, 0.12, 0.46, 0.55, 0.7, 0.95];   // the gas colour: deep edge, pale core; it eases to the world tint
const BLOB = 58;              // width in px of the soft patch each particle uncovers
const ART_X = 5200, ART_Y = 3600, PRJ_X = 1750, PRJ_Y = 1200;   // artists sit far apart on the canvas; one artist's shows sit close together
const FIT_W = 0.445, FIT_H = 0.5, HN = 9000;                  // how much of the view a production fills (matched to Kid Cudi Tour 2026), and how many loose particles sketch a stage you are passing

let SHOWS = [], cur = null, loadToken = 0, loading = 0;
let worldFn = null;                                           // gives each world particle its colour: silver-blue at rest, a pale tint beside the chosen show's colour
let gl, MAXB, HF, lprog, lloc = {}, pprog, ploc = {}, qprog, qloc = {}, gprog, gloc = {}, hprog, hloc = {}, oprog, oloc = {}, ofbo, otex;
let posBuf, colBuf, seedBuf, quadBuf, fbo, ftex, fw = 0, fh = 0;
let W = 1, H = 1, dpr = 1, lastT = 0;
let NA = NP, fAcc = 0, fN = 0, cAcc = 0;                      // how many particles are live right now: fewer if this device is struggling to keep up
const CS = 40; let gW = 0, gH = 0, grid = null;               // the current is worked out on a coarse grid each frame and read off per particle
let nzTex = null; let camX = 0, camY = 0, camTX = 0, camTY = 0;                // the canvas point at the middle of the view, and where it is heading
let mx = 0, my = 0, mOn = false, drag = null, touching = false;
const BAND_PULL = 1.0, BAND_DRAG = 1.45;   // the orbit's rubber band: how hard the pointer pulls, and how quickly the swing dies down
let oyawTo = 0, oelTo = 0, oyawV = 0, oelV = 0;
let oyaw = 0, oel = 0;          // live orbit: how far the pointer has swung the camera round and above the model
let lmx = 0, lmy = 0, bvx = 0, bvy = 0, bsp = 0, bnx = 0, bny = 0, brushOn = false;   // the pointer's own speed and direction, for brushing particles
let flowX = 0, flowY = 0;                                     // how far the particles have been carried, which on a long hop is less than the canvas really moved
const HOP = 1900, HOP_MS = 5000;                              // the longest distance a trip appears to cover, and the longest it may take
let lineA = 0, boost = 1, form = 0, formTo = 0, mOver = false;          // form: how far the focused show has gathered, 0 loose to 1 complete
let picked = null, hoverT = null;                             // the show chosen by a click or reached by a slow trip; nothing is picked on the home view
let mshow = null, planned = null, departAt = 0, travel = null;      // the show particles are bound to; a trip waiting to start; the trip under way
let lbShow = null, lbIndex = 0, lastFocus = null;
let wallOn = false;              // the photo wall is showing in place of the model
let linesBackAt = 0;
let leaving = false, keepIn = 0;   // leaving: the old model's lines are fading out. keepIn: while the view travels, every gathering spot is folded into the screen
let wallGather = false, wallHold = false, wallK = 0, wallTimers = [], wtx = null, wty = null;   // the hand-over between model and photos: particles leave the lines and pool where each photo will be
const WALL_N = 6;                // how many photos the wall shows; a fresh random pick on every visit

// one particle = a place, a speed, two random numbers, a state (0 drifting, 1 on the model, 2 over a photo) and a target
const px = new Float32Array(NP), py = new Float32Array(NP), vx = new Float32Array(NP), vy = new Float32Array(NP);
const lvl = new Float32Array(NP), s1 = new Float32Array(NP), s2 = new Float32Array(NP), st = new Uint8Array(NP), ti = new Int32Array(NP);
const twx = new Float32Array(NP), twy = new Float32Array(NP);
const kt = new Float32Array(NP), was = new Uint8Array(NP); let dissolve = false;   /* kt: how much of the let-go gust a particle still feels. was: it was holding a spot on a drawing last frame. dissolve: a drawing is being left */
const posArr = new Float32Array(NP * 3), colArr = new Float32Array(NP * 3), tcol = new Float32Array(NP * 3), wcol = new Float32Array(NP * 3), order = new Int32Array(NP), sd = new Float32Array(NP);
let t3 = null, proj = null;                                   // the model's resting points in 3D, and where they land on screen this frame

/* ---------- small matrix helpers (column-major, as WebGL expects) ---------- */
function perspective(fovy, aspect, near, far) { const f = 1 / Math.tan(fovy / 2), n = 1 / (near - far); return [f / aspect, 0, 0, 0, 0, f, 0, 0, 0, 0, (far + near) * n, -1, 0, 0, 2 * far * near * n, 0]; }
function lookAt(e, c) {
  let zx = e[0] - c[0], zy = e[1] - c[1], zz = e[2] - c[2]; let l = Math.hypot(zx, zy, zz); zx /= l; zy /= l; zz /= l;
  let xx = zz, xy = 0, xz = -zx; l = Math.hypot(xx, xz) || 1; xx /= l; xz /= l;           // x = up(0,1,0) cross z
  const yx = zy * xz - zz * xy, yy = zz * xx - zx * xz, yz = zx * xy - zy * xx;
  return [xx, yx, zx, 0, xy, yy, zy, 0, xz, yz, zz, 0, -(xx * e[0] + xy * e[1] + xz * e[2]), -(yx * e[0] + yy * e[1] + yz * e[2]), -(zx * e[0] + zy * e[1] + zz * e[2]), 1];
}
function mul(a, b) { const o = new Array(16); for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r] * b[c * 4] + a[4 + r] * b[c * 4 + 1] + a[8 + r] * b[c * 4 + 2] + a[12 + r] * b[c * 4 + 3]; return o; }

/* ---------- WebGL ---------- */
function initGL() {
  const canvas = $('gl');
  gl = canvas.getContext('webgl', { antialias: true, alpha: false });
  if (!gl) return false;
  const sh = (type, src) => { const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s); return s; };
  const link = (v, f) => { const p = gl.createProgram(); gl.attachShader(p, sh(gl.VERTEX_SHADER, v)); gl.attachShader(p, sh(gl.FRAGMENT_SHADER, f)); gl.linkProgram(p); return gl.getProgramParameter(p, gl.LINK_STATUS) ? p : null; };
  const names = (p, at, un) => { const o = {}; for (const a of at) o[a] = gl.getAttribLocation(p, a); for (const u of un) o[u] = gl.getUniformLocation(p, u); return o; };
  // the show's line model
  lprog = link('attribute vec3 p;attribute vec3 c;uniform mat4 m;uniform vec3 eye;uniform float r;uniform vec3 ctr;uniform float fr;varying vec4 col;void main(){gl_Position=m*vec4(p,1.0);float d=distance(p,eye)/r;float fade=clamp(1.75-d*0.72,0.22,1.0);float out_=distance(p.xz,ctr.xz)/fr;float focus=clamp(1.0-(out_-1.1)/0.9,0.06,1.0);col=vec4(c*fade*focus,1.0);}',
    'precision mediump float;varying vec4 col;uniform float a;void main(){gl_FragColor=vec4(col.rgb*a,1.0);}');
  // particles: drawn once as wide soft patches into a hidden picture (how much to uncover), and once as small bright dots
  pprog = link(('attribute vec3 p;attribute float sd;attribute vec3 c;uniform vec2 res;uniform float size,gain,mono,side;varying vec3 col;varying float vb;void main(){gl_Position=vec4(p.x/res.x*2.0-1.0,1.0-p.y/res.y*2.0,0.0,1.0);float bnd=step(2.0,p.z);float dz=mix(p.z*0.5+0.5,0.5,bnd);float star=step(0.998,sd)*(1.0-mono)*(1.0-bnd);gl_PointSize=size*mix(1.0,(0.5+0.6*sd)*(0.55+0.95*dz)*mix(1.0,ONLINE_SIZE,bnd),1.0-mono)*(1.0+0.6*star);col=mix(c*(0.32+0.68*dz)*(1.0+0.3*star)*mix(1.0,ONLINE_GAIN,bnd),vec3(1.0,max(c.r,max(c.g,c.b)),0.0),mono)*gain;vb=smoothstep(0.1,-0.25,p.z)*(1.0-mono);if(side*p.z<0.0)gl_Position=vec4(2.0,2.0,2.0,1.0);}').replace('ONLINE_SIZE', ONLINE_SIZE.toFixed(3)).replace('ONLINE_GAIN', ONLINE_GAIN.toFixed(3)),
    'precision mediump float;varying vec3 col;varying float vb;uniform sampler2D occ;uniform vec2 fres;uniform float os;void main(){float d=length(gl_PointCoord-0.5);float a=smoothstep(0.5,0.0,d);float hid=vb*os*texture2D(occ,gl_FragCoord.xy/fres).r;gl_FragColor=vec4(col*a*a*(1.0-hid),1.0);}');   // p.z is the particle's depth, from -1 far behind to 1 right in front: near ones are bigger and brighter, and ones behind vanish where a solid face of the model covers them
  // the solid faces of the focused model (decks, screens, walls), drawn flat into a second hidden picture
  oprog = link('attribute vec3 p;uniform mat4 m;void main(){gl_Position=m*vec4(p,1.0);}', 'precision mediump float;void main(){gl_FragColor=vec4(1.0);}');
  // a photo, shown only as far as the hidden picture says particles have gathered over it
  qprog = link('attribute vec2 q;uniform vec4 rect;uniform vec2 res;varying vec2 uv;void main(){uv=q;vec2 p=rect.xy+q*rect.zw;gl_Position=vec4(p.x/res.x*2.0-1.0,1.0-p.y/res.y*2.0,0.0,1.0);}',
    'precision mediump float;varying vec2 uv;uniform sampler2D tex,mask;uniform vec2 fres;uniform float boost;void main(){float d=texture2D(mask,gl_FragCoord.xy/fres).r*boost;float m=smoothstep(0.08,0.5,d);vec2 e=min(uv,1.0-uv);float edge=smoothstep(0.0,0.03,min(e.x,e.y));gl_FragColor=vec4(texture2D(tex,uv).rgb*m*(0.25+0.75*edge),m);}');
  // the gas: a soft glow wherever particles lie thick, deep-coloured at its thin edges and pale at its core, so the dust reads as clouds and not as loose dots
  gprog = link('attribute vec2 q;void main(){gl_Position=vec4(q*2.0-1.0,0.0,1.0);}',
    /* Smoke. The thickness of the particles is read through a slowly drifting noise picture: the noise bends where the thickness is looked up, so the edges curl into
       tendrils, and it thins the result in streaks, so the body is wisps with gaps, not a smooth blob. The brightness rises gently with thickness and has no hard edge. */
    ('precision mediump float;uniform sampler2D mask,occ,nz;uniform vec2 fres,off;uniform vec3 deep,pale;uniform float k,os,t,sc;void main(){vec2 u=gl_FragCoord.xy/fres;vec2 p=(gl_FragCoord.xy+off)*sc;' +
    'float a=texture2D(nz,p+vec2(0.0,t*0.0045)).r,b=texture2D(nz,p*1.13+vec2(0.37,0.61)-vec2(t*0.0038,0.0)).r;vec2 w=vec2(a,b)-0.5;vec2 asp=vec2(fres.y/fres.x,1.0);vec2 uw=u+w*asp*SWARP;vec2 r=asp*SBLUR;' +
    'float d=0.36*texture2D(mask,uw).g+0.16*(texture2D(mask,uw+vec2(r.x,r.y)).g+texture2D(mask,uw+vec2(-r.x,r.y)).g+texture2D(mask,uw+vec2(r.x,-r.y)).g+texture2D(mask,uw-vec2(r.x,r.y)).g);' +
    'vec2 q1=vec2(p.x*0.80-p.y*0.60,p.x*0.60+p.y*0.80),q2=vec2(p.x*0.47+p.y*0.88,-p.x*0.88+p.y*0.47);float s1=texture2D(nz,q1*2.6+w*0.30+vec2(t*0.0034,-t*0.0027)).r,s2=texture2D(nz,q2*6.3-w*0.22+vec2(-t*0.0051,t*0.0043)).r;float wisp=smoothstep(0.30,0.78,s1*0.62+s2*0.38);' +
    'float g=1.0-exp(-max(d-SFLOOR,0.0)*SDENS);g*=0.10+1.55*wisp;g=min(g,1.0);vec3 c=mix(deep,pale,g)*g;gl_FragColor=vec4(c*k*(1.0-os*texture2D(occ,u).r),1.0);}').replace(/SWARP/g, SWARP.toFixed(3)).replace(/SBLUR/g, SBLUR.toFixed(4)).replace(/SDENS/g, SDENS.toFixed(1)).replace(/SFLOOR/g, SFLOOR.toFixed(3)));
  // a stage you are passing: a loose, shimmering cloud of particles in its shape, not yet pulled tight
  hprog = link('attribute vec3 p;attribute vec3 c;attribute float sd;uniform mat4 m;uniform vec3 ctr;uniform float fr,t,amp,size,a;varying vec3 col;void main(){vec3 q=p+amp*(0.25+sd)*vec3(sin(t*0.5+sd*40.0),sin(t*0.43+sd*71.0),cos(t*0.37+sd*23.0));gl_Position=m*vec4(q,1.0);gl_PointSize=size*(0.6+sd);float out_=distance(p.xz,ctr.xz)/fr;float focus=clamp(1.0-(out_-1.1)/0.9,0.06,1.0);col=c*a*focus;}',
    'precision mediump float;varying vec3 col;void main(){float d=length(gl_PointCoord-0.5);float a=smoothstep(0.5,0.0,d);gl_FragColor=vec4(col*a*a,1.0);}');
  if (!lprog || !pprog || !qprog || !hprog || !oprog || !gprog) return false;
  oloc = names(oprog, ['p'], ['m']);
  hloc = names(hprog, ['p', 'c', 'sd'], ['m', 'ctr', 'fr', 't', 'amp', 'size', 'a']);
  lloc = names(lprog, ['p', 'c'], ['m', 'eye', 'r', 'ctr', 'fr', 'a']);
  ploc = names(pprog, ['p', 'sd', 'c'], ['res', 'size', 'gain', 'mono', 'occ', 'fres', 'os', 'side']);
  gloc = names(gprog, ['q'], ['mask', 'occ', 'fres', 'deep', 'pale', 'k', 'os', 'nz', 'off', 't', 'sc']);
  qloc = names(qprog, ['q'], ['rect', 'res', 'tex', 'mask', 'fres', 'boost']);
  posBuf = gl.createBuffer(); colBuf = gl.createBuffer(); seedBuf = gl.createBuffer(); quadBuf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([0, 0, 1, 0, 0, 1, 1, 1]), gl.STATIC_DRAW);
  gl.bindBuffer(gl.ARRAY_BUFFER, posBuf); gl.bufferData(gl.ARRAY_BUFFER, posArr, gl.DYNAMIC_DRAW);
  MAXB = gl.getExtension('EXT_blend_minmax');
  const hf = gl.getExtension('OES_texture_half_float'); gl.getExtension('OES_texture_half_float_linear'); HF = hf && gl.getExtension('EXT_color_buffer_half_float') ? hf.HALF_FLOAT_OES : null;
  { /* the smoke's texture: a small repeating picture of soft cloudy noise, made once */
    const NZ = 256, px = new Uint8Array(NZ * NZ), lat = (per, seed) => { const g = new Float32Array(per * per); let x = seed; for (let i = 0; i < g.length; i++) { x = (x * 1664525 + 1013904223) >>> 0; g[i] = x / 4294967296; } return g; };
    const octs = [[5, 0.30], [9, 0.28], [17, 0.21], [33, 0.13], [64, 0.08]].map(([per, amp], i) => ({ per, amp, g: lat(per, 977 + i * 131) }));
    for (let y = 0; y < NZ; y++) for (let x = 0; x < NZ; x++) { let v = 0; for (const o of octs) { const fx = x / NZ * o.per, fy = y / NZ * o.per, ix = Math.floor(fx), iy = Math.floor(fy), tx = fx - ix, ty = fy - iy, sx = tx * tx * (3 - 2 * tx), sy = ty * ty * (3 - 2 * ty), x1 = (ix + 1) % o.per, y1 = (iy + 1) % o.per;
      v += o.amp * ((o.g[iy * o.per + ix] * (1 - sx) + o.g[iy * o.per + x1] * sx) * (1 - sy) + (o.g[y1 * o.per + ix] * (1 - sx) + o.g[y1 * o.per + x1] * sx) * sy); } px[y * NZ + x] = Math.max(0, Math.min(255, v * 255)); }
    nzTex = gl.createTexture(); gl.activeTexture(gl.TEXTURE3); gl.bindTexture(gl.TEXTURE_2D, nzTex); gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1); gl.texImage2D(gl.TEXTURE_2D, 0, gl.LUMINANCE, NZ, NZ, 0, gl.LUMINANCE, gl.UNSIGNED_BYTE, px);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.LINEAR); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.REPEAT); gl.activeTexture(gl.TEXTURE0); }
  fbo = gl.createFramebuffer(); ftex = gl.createTexture(); ofbo = gl.createFramebuffer(); otex = gl.createTexture();
  gl.blendFunc(gl.ONE, gl.ONE); gl.disable(gl.DEPTH_TEST); gl.clearColor(0, 0, 0, 1);
  return true;
}

function resize() {
  const c = $('gl'); dpr = Math.min(window.devicePixelRatio || 1, window.innerWidth > 860 ? 1.5 : 3); /* a phone's screen is small and very dense: drawn at its full sharpness, or lines go soft and fat and particles blocky */ W = c.clientWidth || 1; H = c.clientHeight || 1;
  const w = Math.round(W * dpr), h = Math.round(H * dpr);
  if (c.width !== w || c.height !== h) { c.width = w; c.height = h; }
  const a = Math.max(2, Math.ceil(w / 2)), b = Math.max(2, Math.ceil(h / 2));
  if (a !== fw || b !== fh) {                                   // the hidden picture is half size; it only holds soft patches
    fw = a; fh = b; gl.bindTexture(gl.TEXTURE_2D, ftex);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    const mk = (type) => { gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, fw, fh, 0, gl.RGBA, type, null); gl.bindFramebuffer(gl.FRAMEBUFFER, fbo); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, ftex, 0); return gl.checkFramebufferStatus(gl.FRAMEBUFFER) === gl.FRAMEBUFFER_COMPLETE; };
    if (!HF || !mk(HF)) { HF = null; mk(gl.UNSIGNED_BYTE); }
    gl.bindTexture(gl.TEXTURE_2D, otex);
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, fw, fh, 0, gl.RGBA, gl.UNSIGNED_BYTE, null); gl.bindFramebuffer(gl.FRAMEBUFFER, ofbo); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, otex, 0);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  }
}

/* ---------- the canvas: where shows and photos sit ---------- */
const src = (show, i, thumb) => 'photos/' + show.id + '/' + String(i + 1).padStart(2, '0') + (thumb ? '-t' : '') + '.jpg';
const viewX = () => W * (window.innerWidth > 860 ? 0.56 : 0.5);          // shows settle a little right of centre, clear of the list

function layout() {
  // Artists go on a wide, loose grid. Each artist's shows sit close together around that artist's spot, so trips between
  // one artist's shows are short and trips between artists are long. Photos are thrown around each show at random sizes, then pushed apart.
  const groups = new Map(); for (const s of SHOWS) { if (!groups.has(s.artist)) groups.set(s.artist, []); groups.get(s.artist).push(s); }
  const cols = Math.ceil(Math.sqrt(groups.size)), keepX = W * FIT_W / 2 + 40, keepY = H * FIT_H / 2 + 40; let gi = 0;
  for (const list of groups.values()) {
    const ax = (gi % cols) * ART_X + (Math.random() - 0.5) * 1200, ay = Math.floor(gi / cols) * ART_Y + (Math.random() - 0.5) * 800, n = list.length, rows = Math.ceil(n / 2); gi++;
    list.forEach((s, j) => { s.x = ax + (n > 1 ? (j % 2 - 0.5) * PRJ_X : 0) + (Math.random() - 0.5) * 240; s.y = ay + (Math.floor(j / 2) - (rows - 1) / 2) * PRJ_Y + (Math.random() - 0.5) * 160; });
  }
  SHOWS.forEach((s) => {
    s.ph = [].map((p, k) => {          // photos no longer sit on the canvas: they have their own wall (see buildWall)
      const w = 170 + Math.random() * Math.random() * 380, h = w * p.h / p.w, a = (k / s.photos.length + Math.random() * 0.08) * 6.2832, d = keepY + 90 + Math.random() * 200;
      return { i: k, w, h, cx: s.x + Math.cos(a) * d * 1.5, cy: s.y + Math.sin(a) * d * 0.72, tex: null, ready: false };
    });
    for (let it = 0; it < 40; it++) for (const A of s.ph) {
      for (const B of s.ph) { if (A === B) continue; const ox = (A.w + B.w) / 2 + 24 - Math.abs(A.cx - B.cx), oy = (A.h + B.h) / 2 + 24 - Math.abs(A.cy - B.cy); if (ox > 0 && oy > 0) { if (ox < oy) A.cx += (A.cx < B.cx ? -1 : 1) * ox * 0.5; else A.cy += (A.cy < B.cy ? -1 : 1) * oy * 0.5; } }
      const kx = keepX + A.w / 2 - Math.abs(A.cx - s.x), ky = keepY + A.h / 2 - Math.abs(A.cy - s.y);          // keep the middle clear for the model
      if (kx > 0 && ky > 0) { if (kx < ky) A.cx += (A.cx < s.x ? -1 : 1) * kx; else A.cy += (A.cy < s.y ? -1 : 1) * ky; }
    }
  });
}

function loadPhotos(s) {
  if (s.loaded) return; s.loaded = true;
  for (const p of s.ph) {
    const img = new Image();
    img.onload = () => {
      p.tex = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, p.tex); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGB, gl.RGB, gl.UNSIGNED_BYTE, img);
      for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
      p.ready = true;
    };
    img.src = src(s, p.i, p.w * dpr < 500);
  }
}

/* ---------- particles ---------- */
function seedParticles() {
  for (let i = 0; i < NP; i++) { colArr[i * 3] = colArr[i * 3 + 1] = colArr[i * 3 + 2] = 0; px[i] = Math.random() * (W + 120) - 60; py[i] = Math.random() * (H + 120) - 60; s1[i] = Math.random(); s2[i] = Math.random(); sd[i] = Math.random(); order[i] = i; const q = Math.random() * 2 - 1, band = Math.random(); lvl[i] = band < 0.24 ? 99 : [-0.55, 0.05, 0.6][i % 3] + Math.sign(q) * Math.pow(Math.abs(q), 2.2) * 0.2; }
  for (let i = NP - 1; i > 0; i--) { const r = Math.floor(Math.random() * (i + 1)), x = order[i]; order[i] = order[r]; order[r] = x; }
  gl.bindBuffer(gl.ARRAY_BUFFER, seedBuf); gl.bufferData(gl.ARRAY_BUFFER, sd, gl.STATIC_DRAW);
  gl.bindBuffer(gl.ARRAY_BUFFER, colBuf); gl.bufferData(gl.ARRAY_BUFFER, colArr, gl.DYNAMIC_DRAW);
  release(); recolour();
}

const silver = (i) => { const w = Math.pow(s2[i], 1.6); return [0.42 + 0.58 * w, 0.58 + 0.42 * w, 0.82 + 0.18 * w]; };

function release() { st.fill(0); t3 = null; }          // every particle goes back to drifting

function recolour() {
  // the world colour of the moment: silver-blue at rest, a pale tint beside the focused show's colour
  const f = worldFn || silver; for (let i = 0; i < NP; i++) { const c = f(i); wcol[i * 3] = c[0]; wcol[i * 3 + 1] = c[1]; wcol[i * 3 + 2] = c[2]; }
}

function focusOn(show) {
  // make a show the current one: the list highlight, the title and the world tint follow it
  if (cur === show) return; cur = show; mark(show);
  if (show) { const tint = worldTint(show.color); worldFn = (i) => tint(0.5 + 0.32 * s2[i]); const a = tint(0.3), b = tint(0.72); gasTo.splice(0, 6, a[0], a[1], a[2], b[0], b[1], b[2]); } else { worldFn = null; gasTo.splice(0, 6, 0.13, 0.12, 0.46, 0.55, 0.7, 0.95); }
  recolour();
}

function worldTint(hex) {
  // The world particles take a pale tint that sits beside the show's colour: the same family, a step round the colour wheel, much lighter.
  const c = hex.replace('#', ''), r = parseInt(c.slice(0, 2), 16) / 255, g = parseInt(c.slice(2, 4), 16) / 255, b = parseInt(c.slice(4, 6), 16) / 255;
  const mxc = Math.max(r, g, b), mnc = Math.min(r, g, b), d = mxc - mnc; let h = 0;
  if (d > 0.02) { h = mxc === r ? ((g - b) / d) % 6 : mxc === g ? (b - r) / d + 2 : (r - g) / d + 4; h = (h * 60 + 360 + 28) % 360; }
  const sat = d > 0.02 ? 0.8 : 0.15;
  return (light) => { const C = (1 - Math.abs(2 * light - 1)) * sat, X = C * (1 - Math.abs((h / 60) % 2 - 1)), m = light - C / 2, k = Math.floor(h / 60); const q = [[C, X, 0], [X, C, 0], [0, C, X], [0, X, C], [X, 0, C], [C, 0, X]][k % 6]; return [q[0] + m, q[1] + m, q[2] + m]; };
}

const rgb = (hex) => { const c = hex.replace('#', ''); return [0, 2, 4].map((k) => parseInt(c.slice(k, k + 2), 16) / 255); };

function loadModel(show) {
  // Fetch a show's lines once and keep them on the graphics card, so its stage can sit faintly at its spot on the canvas.
  if (show.m) return Promise.resolve(show.m);
  if (show.mp) return show.mp;
  loading++;
  show.mp = fetch('data/' + show.id + '.json').then((r) => { if (!r.ok) throw new Error(r.status); return r.json(); }).then((data) => {
    // data.b64 is one run of 16-bit integers: x,y,z for each line end, layer after layer; layer.k counts its lines.
    const bin = atob(data.b64), bytes = new Uint8Array(bin.length); for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    const a = new Int16Array(bytes.buffer), n = a.length / 3, arr = new Float32Array(n * 6), sc0 = rgb(show.color); let o = 0, i = 0;
    for (const L of data.layers) {
      const k = L.v ? 0.42 : 1, r = sc0[0] * k, g = sc0[1] * k, b = sc0[2] * k, end = i + L.k * 6;   // every layer takes the show's one colour; the venue is the same colour, only quieter
      for (; i < end; i += 3) { arr[o++] = a[i] / UNIT; arr[o++] = a[i + 1] / UNIT; arr[o++] = a[i + 2] / UNIT; arr[o++] = r; arr[o++] = g; arr[o++] = b; }
    }
    const buf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buf); gl.bufferData(gl.ARRAY_BUFFER, arr, gl.STATIC_DRAW);
    // a few thousand loose points along the production's own lines, for the passing-by sketch
    const nl = n / 2, cum = new Float64Array(nl); let tot = 0, li = 0, lo = 0; i = 0;
    for (const L of data.layers) for (const end = i + L.k * 6; i < end; i += 6, li++) { tot += Math.hypot(a[i + 3] - a[i], a[i + 4] - a[i + 1], a[i + 5] - a[i + 2]) * (L.v ? 0.1 : 1); cum[li] = tot; }
    const hp = new Float32Array(HN * 7);
    for (let p = 0; p < HN; p++) { const u = (p + Math.random()) / HN * tot; while (lo < nl - 1 && cum[lo] < u) lo++; const j = lo * 6, f = Math.random(), q = p * 7; hp[q] = (a[j] + (a[j + 3] - a[j]) * f) / UNIT; hp[q + 1] = (a[j + 1] + (a[j + 4] - a[j + 1]) * f) / UNIT; hp[q + 2] = (a[j + 2] + (a[j + 5] - a[j + 2]) * f) / UNIT; hp[q + 3] = arr[lo * 12 + 3]; hp[q + 4] = arr[lo * 12 + 4]; hp[q + 5] = arr[lo * 12 + 5]; hp[q + 6] = Math.random(); }
    const hbuf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, hbuf); gl.bufferData(gl.ARRAY_BUFFER, hp, gl.STATIC_DRAW);
    show.m = { buf, hbuf, count: n, a, layers: data.layers, h: 0, obuf: null, on: 0 }; loading--;
    // its solid faces come separately and are optional: without them particles simply pass in front
    const mm0 = show.m; fetch('data/' + show.id + '.occ.json').then((r) => (r.ok ? r.json() : null)).then((o) => {
      if (!o || !o.n || show.m !== mm0) return; const ob = atob(o.b64), by = new Uint8Array(ob.length); for (let k = 0; k < ob.length; k++) by[k] = ob.charCodeAt(k);
      const q = new Int16Array(by.buffer), f = new Float32Array(q.length); for (let k = 0; k < q.length; k++) f[k] = q[k] / UNIT;
      mm0.obuf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, mm0.obuf); gl.bufferData(gl.ARRAY_BUFFER, f, gl.STATIC_DRAW); mm0.on = o.n * 3;
    }).catch(() => {});
    // keep at most eight models loaded: drop the one furthest from the view
    const have = SHOWS.filter((q) => q.m && q !== cur && q !== mshow && q !== show);
    if (have.length > 7) { have.sort((p, q) => Math.hypot(q.x - camX, q.y - camY) - Math.hypot(p.x - camX, p.y - camY)); const far = have[0]; gl.deleteBuffer(far.m.buf); gl.deleteBuffer(far.m.hbuf); if (far.m.obuf) gl.deleteBuffer(far.m.obuf); far.m = null; far.mp = null; }
    return show.m;
  }).catch((e) => { loading--; show.mp = null; throw e; });
  return show.mp;
}

function bind(show) {
  const a = show.m.a, nl = a.length / 6, cum = new Float64Array(nl), lcol = new Float32Array(nl * 3), sc0 = rgb(show.color); let tot = 0, li = 0, i = 0;
  for (const L of show.m.layers) {
    const k = L.v ? 0.42 : 1, r = sc0[0] * k, g = sc0[1] * k, b = sc0[2] * k, end = i + L.k * 6;
    for (; i < end; i += 6, li++) { tot += Math.hypot(a[i + 3] - a[i], a[i + 4] - a[i + 1], a[i + 5] - a[i + 2]) * (L.v ? 0.12 : 1); cum[li] = tot; lcol[li * 3] = r; lcol[li * 3 + 1] = g; lcol[li * 3 + 2] = b; }   // longer lines get more particles; the venue gets few
  }
  st.fill(0); mshow = show;
  // Some particles get a resting point on a real line of the model; if the show has photos, others get a point over a photo. The rest keep drifting.
  const hasPh = show.ph.length > 0, K = Math.floor(NP * (hasPh ? 0.34 : 0.42)), KP = hasPh ? Math.floor(NP * 0.48) : 0;
  t3 = new Float32Array(K * 3); proj = new Float32Array(K * 2); let lo = 0;
  for (let p = 0; p < K; p++) {
    const u = (p + Math.random()) / K * tot; while (lo < nl - 1 && cum[lo] < u) lo++;
    const j = lo * 6, f = Math.random(), id = order[(p * 7919) % K];          // a scattered pick, so they do not arrive layer by layer
    t3[p * 3] = (a[j] + (a[j + 3] - a[j]) * f) / UNIT; t3[p * 3 + 1] = (a[j + 1] + (a[j + 4] - a[j + 1]) * f) / UNIT; t3[p * 3 + 2] = (a[j + 2] + (a[j + 5] - a[j + 2]) * f) / UNIT;
    st[id] = 1; ti[id] = p; tcol[id * 3] = lcol[lo * 3] * 0.9; tcol[id * 3 + 1] = lcol[lo * 3 + 1] * 0.9; tcol[id * 3 + 2] = lcol[lo * 3 + 2] * 0.9;
  }
  if (KP) {
    const areas = show.ph.map((p) => p.w * p.h), sum = areas.reduce((x, y) => x + y, 0);
    for (let p = 0; p < KP; p++) {
      const id = order[K + p]; let u = Math.random() * sum, k = 0; while (k < areas.length - 1 && u > areas[k]) { u -= areas[k]; k++; }
      const P = show.ph[k]; st[id] = 2; twx[id] = P.cx - show.x + (Math.random() - 0.5) * P.w; twy[id] = P.cy - show.y + (Math.random() - 0.5) * P.h;
    }
  }
}

function place(s) {
  // Where a show sits on screen. A trip never lasts more than five seconds, so on a long hop the distance is faked: the show
  // you leave slides away, and the one you are going to slides in, as if they were only a short flight apart. Nothing rushes.
  const f = travel && (s === travel.to || s === travel.from) ? travel.f : 1;
  return [viewX() + (s.x - camX) * f, H / 2 + (s.y - camY) * f];
}
const skipped = (s) => !!travel && travel.f < 1 && s !== travel.to && s !== travel.from;      // on a long hop the shows in between are not flown over

function startTrip(show, slow, now) {
  // A click gives a trip of at most five seconds. Resting the pointer on a name in the list gives the same trip at about a third of the speed.
  const d = Math.hypot(show.x - camX, show.y - camY); if (d <= 2) { if (slow) picked = show; return; }
  const dur = reduced ? 1 : slow ? Math.min(15000, Math.max(8000, d * 8)) : Math.min(HOP_MS, Math.max(2600, d * 2.6));
  travel = { x0: camX, y0: camY, x1: show.x, y1: show.y, t0: now, dur, slow, f: Math.min(1, HOP / d), to: show, from: SHOWS.find((q) => Math.hypot(q.x - camX, q.y - camY) < 60) || null };
}

function cancelTrip() {
  // Stop a slow trip where it is. On a long hop the distance was being faked, so the view is set down beside whichever show is on screen: the one it left, or the one it had nearly reached.
  if (!travel) return; const k = Math.min(1, (performance.now() - travel.t0) / travel.dur), e = k * k * k * (k * (k * 6 - 15) + 10), f = travel.f;
  if (e < 0.5) { camX = travel.x0 + (camX - travel.x0) * f; camY = travel.y0 + (camY - travel.y0) * f; } else { camX = travel.x1 - (travel.x1 - camX) * f; camY = travel.y1 - (travel.y1 - camY) * f; }
  camTX = camX; camTY = camY; travel = null; focusOn(picked);
}

function modelMatrix(show, now) {
  // Each model keeps its own slow-turning 3D view, shrunk and slid to its spot on the canvas.
  // The orbit is live: the pointer's place on the screen swings the camera round the model (left and right) and lifts or lowers it.
  const yaw = reduced ? 0.25 : Math.sin(now / 5200 + show.x * 0.001) * 0.16 + oyaw, el = 0.2 + oel,   // a small idle sway, plus the live orbit steered by the pointer
     aspect = W / H, fov = 0.62, dist = show.r * 3.4, t = show.t;
  const eye = [t[0] + dist * Math.sin(yaw) * Math.cos(el), t[1] + dist * Math.sin(el), t[2] + dist * Math.cos(yaw) * Math.cos(el)];
  const m = mul(perspective(fov, aspect, dist * 0.02, dist * 8), lookAt(eye, [t[0], t[1] * 0.9, t[2]]));
  // every production is scaled to fill the same share of the view, and centred on its own middle
  const sc = Math.min(FIT_W / (show.fw || 0.57), FIT_H / (show.fh || 0.64)) * Math.min(1, aspect * 0.75), [sx, sy] = place(show);
  return { m: mul([sc, 0, 0, 0, 0, sc, 0, 0, 0, 0, 1, 0, sx / W * 2 - 1 - (show.fx || 0) * sc, 1 - sy / H * 2 - (show.fy || 0) * sc, 0, 1], m), eye, dist };
}

function step(dt, now, mm) {
  // The view moves slowly and softly: a long glide that eases out of rest and into rest, never a cut.
  let nx, ny;
  const pf = travel ? travel.f : 1;
  if (travel) { const k = Math.min(1, (now - travel.t0) / travel.dur), e = k * k * k * (k * (k * 6 - 15) + 10); nx = travel.x0 + (travel.x1 - travel.x0) * e; ny = travel.y0 + (travel.y1 - travel.y0) * e; camTX = nx; camTY = ny; if (k >= 1) { if (travel.slow) picked = travel.to; travel = null; } }
  else { const ez = reduced ? 1 : Math.min(1, dt * 2.4); nx = camX + (camTX - camX) * ez; ny = camY + (camTY - camY) * ez; }
  const dx = (nx - camX) * pf, dy = (ny - camY) * pf; camX = nx; camY = ny; flowX += dx; flowY += dy;          // particles are carried only the apparent distance
  { // how fast and which way the pointer is moving, smoothed; capped so a quick flick is still a gentle brush
    const ok = mOn && !drag && !reduced && dt > 0, rx = ok ? (mx - lmx) / dt : 0, ry = ok ? (my - lmy) / dt : 0, e = Math.min(1, dt * 9); lmx = mx; lmy = my;
    bvx += (rx - bvx) * e; bvy += (ry - bvy) * e; bsp = Math.hypot(bvx, bvy); if (bsp > 520) { bvx *= 520 / bsp; bvy *= 520 / bsp; bsp = 520; }
    // live orbit: pointer left/right of the middle swings the camera up to about 50 degrees either way; up/down raises or lowers it.
    // The pointer steers the orbit wherever it is on the page, the show list included. Off the page, mid-drag or on touch, the camera holds where it is.
    if (mOn && !drag && !reduced && W > 0) { oyawTo = (mx / W - 0.5) * 1.75; oelTo = Math.max(-0.14, Math.min(0.34, (0.5 - my / H) * 0.6 + 0.04)); /* pointer high on the page lifts the camera; pointer low drops it */ }
    // The model is on a rubber band, not a rod: the pointer pulls on a soft spring and the model, which has weight, swings after it,
    // runs a little past, and settles. Moving the pointer away leaves it to coast to where it was last pulled.
    if (!reduced) { const h = Math.min(dt, 0.033); oyawV += ((oyawTo - oyaw) * BAND_PULL - oyawV * BAND_DRAG) * h; oyaw += oyawV * h; oelV += ((oelTo - oel) * BAND_PULL - oelV * BAND_DRAG) * h; oel += oelV * h; }
    brushOn = bsp > 4; if (brushOn) { bnx = bvx / bsp; bny = bvy / bsp; } }
  keepIn += ((travel || planned ? 1 : 0) - keepIn) * Math.min(1, dt * (travel || planned ? 6 : 1.1));          // on arrival the fold eases out and the model opens to its true shape
  const kin = keepIn > 0.004 ? keepIn : 0, hw = W / 2, hh = H / 2, kax = 0.35 * hw, kmx = 0.6 * hw, kay = 0.35 * hh, kmy = 0.6 * hh;
  const [bx, by] = mshow ? place(mshow) : [0, 0];
  const t = reduced ? 0 : now / 1000, vx0 = viewX(), hy = H / 2;
  if (t3 && mm) { const m = mm.m; for (let p = 0, K = t3.length / 3; p < K; p++) { const x = t3[p * 3], y = t3[p * 3 + 1], z = t3[p * 3 + 2], w = m[3] * x + m[7] * y + m[11] * z + m[15]; proj[p * 2] = ((m[0] * x + m[4] * y + m[8] * z + m[12]) / w * 0.5 + 0.5) * W; proj[p * 2 + 1] = (0.5 - (m[1] * x + m[5] * y + m[9] * z + m[13]) / w * 0.5) * H; } }
  const k1 = 0.0021, k2 = 0.0027, k3 = 0.0034, k4 = 0.0061, k5 = 0.0053, S = reduced ? 0 : 8500 * SPEED, relax = Math.min(1, dt * 1.3), cr = Math.min(1, dt * 0.9), orb = reduced ? 0 : 20 * SPEED + 36 * form;
  // One smooth, slowly changing landscape of hills and hollows. Particles travel along its contour lines, like water round a hill.
  // It is worked out once per frame at grid points 40 px apart; each particle reads its height and slope from the four points around it.
  const nW = Math.ceil((W + 160) / CS) + 2, nH = Math.ceil((H + 160) / CS) + 2; if (nW !== gW || nH !== gH) { gW = nW; gH = nH; grid = new Float32Array(nW * nH * 3); }
  for (let j = 0, o = 0; j < gH; j++) {
    const wy = j * CS - 80 + flowY, a2 = wy * k2 + t * 0.028, a5 = wy * k5 + t * 0.05, sa2 = Math.sin(a2), ca2 = Math.cos(a2), sa5 = Math.sin(a5), ca5 = Math.cos(a5);
    for (let i = 0; i < gW; i++, o += 3) {
      const wx = i * CS - 80 + flowX, a1 = wx * k1 + t * 0.035, a3 = (0.6 * wx + 0.8 * wy) * k3 - t * 0.04, a4 = wx * k4 - t * 0.06, sa1 = Math.sin(a1), ca1 = Math.cos(a1), ca3 = Math.cos(a3), sa4 = Math.sin(a4), ca4 = Math.cos(a4);
      grid[o] = sa1 * ca2 + 0.3 * Math.sin(a3) + 0.5 * sa4 * sa5;
      grid[o + 1] = ca1 * ca2 * k1 + 0.3 * ca3 * 0.6 * k3 + 0.5 * ca4 * sa5 * k4; grid[o + 2] = -sa1 * sa2 * k2 + 0.3 * ca3 * 0.8 * k3 + 0.5 * sa4 * ca5 * k5;
    }
  }
  const gx1 = gW - 1.001, gy1 = gH - 1.001, row = gW * 3;
  for (let i = 0; i < NA; i++) {
    // Every drifting particle is on a slow loop in depth: it swells and brightens as it comes forward, shrinks and dims as it goes back,
    // and while it is at the back it passes behind photos and behind the solid faces of the model.
    const zz = Math.sin(s2[i] * 6.2832 + t * (0.14 + 0.2 * sd[i]));
    let landed = false; const free = st[i] === 0 || s1[i] >= form, dep = free ? 0.3 + 0.7 * sd[i] : 1;
    let x = px[i] - dx * dep, y = py[i] - dy * dep;
    let u = (x + 80) / CS, v = (y + 80) / CS; u = u < 0 ? 0 : u > gx1 ? gx1 : u; v = v < 0 ? 0 : v > gy1 ? gy1 : v;
    const iu = u | 0, iv = v | 0, fu = u - iu, fv = v - iv, o = (iv * gW + iu) * 3, w00 = (1 - fu) * (1 - fv), w10 = fu * (1 - fv), w01 = (1 - fu) * fv, w11 = fu * fv;
    const psi = grid[o] * w00 + grid[o + 3] * w10 + grid[o + row] * w01 + grid[o + row + 3] * w11, gx = grid[o + 1] * w00 + grid[o + 4] * w10 + grid[o + row + 1] * w01 + grid[o + row + 4] * w11, gy = grid[o + 2] * w00 + grid[o + 5] * w10 + grid[o + row + 2] * w01 + grid[o + row + 5] * w11;
    const sp = S * (0.45 + s1[i]), fx = gy * sp, fy = -gx * sp;
    // Clouds: the landscape's contour lines are lit as long winding ribbons with bright cores, and the ground between them is left nearly dark.
    // A particle is bright while it is inside a ribbon and fades as it drifts out, so the dust reads as gas clouds with empty space between them.
    const pf1 = psi * CLOUD_F, fr1 = pf1 - Math.floor(pf1), tri = fr1 < 0.5 ? 1 - 2 * fr1 : 2 * fr1 - 1, bg = 0.5 + 0.42 * psi, big = bg < 0.12 ? 0.12 : bg > 1 ? 1 : bg;
    let nb = 0.05 + 1.3 * tri * tri * (0.4 + 0.6 * big); if (sd[i] > 0.998 && nb < 0.5) nb = 0.5;          // a few lone stars stay lit in the dark
    if (free) {
      // Each particle also has a home contour and is eased onto it. Most share a few heights, so they gather into long winding bands
      // with soft edges, like the arms of a nebula, while the rest drift freely and fill the dark between.
      const lv = lvl[i], pl = lv > 50 ? 0 : -0.36 * (psi - lv) / (gx * gx + gy * gy + 7e-6); let ux = fx + gx * pl, uy = fy + gy * pl;          // the pull fades on flat ground, so nothing piles up on a hilltop
      const pm = Math.hypot(ux - fx, uy - fy); if (pm > 45) { ux = fx + (ux - fx) * 45 / pm; uy = fy + (uy - fy) * 45 / pm; }
      if (brushOn) {
        // The pointer brushes the particles like a hand across sand: those within about 120 px are carried a short way in the direction it moves and
        // eased apart to either side. A still pointer does nothing, and the brushed trail slowly drifts back into the clouds.
        const ex = x - mx, ey = y - my, r2 = ex * ex + ey * ey;
        if (r2 < 32400) { const g = Math.exp(-r2 / 6000) * (0.6 + 0.8 * s2[i]), side = (ex * bny + ey * -bnx) > 0 ? 1 : -1; ux += (bvx * 0.68 + bny * side * bsp * 0.1) * g; uy += (bvy * 0.68 - bnx * side * bsp * 0.1) * g; }
      }
      ux -= orb * zz;                                              // the slow orbit: particles in front slide one way, those behind slide back the other
      if (was[i]) { was[i] = 0; if (dissolve) kt[i] = 1; }
      if (kt[i] > 0) {
        /* Leaving a drawing: a grain that has just let go is caught by the current at once, several times stronger than the normal drift, with a small push of its own strand,
           so the drawing breaks up into moving streams and never sits as a still cloud. The gust eases off over about two seconds into the ordinary drift. */
        const k = kt[i], ph = ((s1[i] * 997 | 0) % STRANDS) * 2.399, fm = Math.hypot(fx, fy) + 1e-6, g = GUST * k * (0.6 + 0.8 * s2[i]), q = Math.min(1, dt * 5);
        ux += (fx / fm * 0.8 + Math.cos(ph) * 0.35) * g; uy += (fy / fm * 0.8 + Math.sin(ph) * 0.35) * g;
        vx[i] += (ux - vx[i]) * q; vy[i] += (uy - vy[i]) * q; kt[i] = k - dt / 2.2;
      } else { vx[i] += (ux - vx[i]) * relax; vy[i] += (uy - vy[i]) * relax; }
    } else {
      was[i] = 1; let gx, gy; if (st[i] === 1) { if (wallGather) { gx = wtx[i]; gy = wty[i]; } else { gx = proj[ti[i] * 2]; gy = proj[ti[i] * 2 + 1];
        if (kin) {          // A spot that is off screen is folded back inside it, nearer the edge the further away it really is. So particles never fly out of view:
          // they gather on the side the show is coming from, as a small distant cluster that grows and opens out as the view arrives.
          let d = gx - hw, a = d < 0 ? -d : d; if (a > kax) { const f = kax + kmx * (1 - 1 / (1 + (a - kax) / 700)); gx += ((d < 0 ? hw - f : hw + f) - gx) * kin; }
          d = gy - hh; a = d < 0 ? -d : d; if (a > kay) { const f = kay + kmy * (1 - 1 / (1 + (a - kay) / 700)); gy += ((d < 0 ? hh - f : hh + f) - gy) * kin; }
        } } } else { gx = twx[i] + bx + Math.sin(t * 0.6 + s1[i] * 40) * 7; gy = twy[i] + by + Math.cos(t * 0.5 + s2[i] * 40) * 7; }
      const ex = gx - x, ey = gy - y, e2 = ex * ex + ey * ey; landed = e2 < 1600;
      if (landed) {
        const k = 1.6 + 4 * s2[i] * s2[i];                         // close in, they settle gently onto their spot, some more slowly than others
        vx[i] += (ex * k - vx[i] * 3.2 + fx * 0.8) * dt; vy[i] += (ey * k - vy[i] * 3.2 + fy * 0.8) * dt;
      } else {
        // Further out they fly under thrust and carry their weight: a steady push toward the spot, a sideways push that bends the path into a long arc,
        // and a slow weave shared by each strand of particles, so strands travel together like tendrils winding through space and spiral in to land.
        const dist = Math.sqrt(e2), ax = ex / dist, ay = ey / dist, strand = (s1[i] * 997 | 0) % STRANDS, ph = strand * 2.399, sgn = strand & 1 ? 1 : -1;
        const far = dist > 460 ? 1 : (dist - 40) / 420, thrust = (dist * 2 < THRUST ? dist * 2 : THRUST) * (0.7 + 0.6 * s2[i]);
        const reach = dist > 460 ? Math.sqrt(dist / 460) : 1;          // the further there is to go, the wider the sweep; it still stays under what would hold an orbit
        const lat = (sgn * ARC + WEAVE * Math.sin(dist * 0.013 + ph + t * 1.5)) * far * reach * thrust, damp = 1.15 + 2.05 * (1 - far);          // the sideways push is kept below what would hold a particle in orbit, so every path spirals in and lands
        vx[i] += (ax * thrust - ay * lat - vx[i] * damp + fx * 0.5) * dt; vy[i] += (ay * thrust + ax * lat - vy[i] * damp + fy * 0.5) * dt;
      }
    }
    x += vx[i] * dt; y += vy[i] * dt;
    // A drifter that leaves one edge comes back on the other, a little way inside and at rest. Without that, one pushed out by the pointer's swirl at an edge
    // landed exactly on the far edge, was carried straight out again, and flickered between top and bottom many times a second.
    if (free) { if (x < -60 || x > W + 60) { const m = W + 60; x = ((x + 30) % m + m) % m - 30; vx[i] = vy[i] = 0; } if (y < -60 || y > H + 60) { const m = H + 60; y = ((y + 30) % m + m) % m - 30; vx[i] = vy[i] = 0; } }   // drifters that leave one edge come back on the other, so the page is never empty
    px[i] = x; py[i] = y; posArr[i * 3] = x; posArr[i * 3 + 1] = y; posArr[i * 3 + 2] = free ? zz : wallGather || !landed ? 1 : 3;          // in flight a particle is full size and bright, so the arcs read clearly; once landed it is drawn small          // 3 marks a particle that is sitting on the model: drawn small, so the drawn lines stay fine
    const j = i * 3, tc = free ? wcol : tcol, tb = free ? nb : 1; colArr[j] += (tc[j] * tb - colArr[j]) * cr; colArr[j + 1] += (tc[j + 1] * tb - colArr[j + 1]) * cr; colArr[j + 2] += (tc[j + 2] * tb - colArr[j + 2]) * cr;   // colours melt from one to the next
  }
}

function frame(now) {
  requestAnimationFrame(frame);
  if (!gl) return;
  const raw = now - (lastT || now), dt = Math.min(0.05, raw / 1000), c0 = performance.now(); lastT = now;
  resize();
  // Going to a show: the old model dissolves first, then the view glides over, and only on arrival does the new one start to gather.
  if (planned && now >= departAt) { startTrip(planned, false, now); planned = null; }
  // The mouse never moves the view and never chooses a show: only dragging, scrolling or choosing a show from the list does.
  // The top-left block that holds the name and the show list is a dead zone for the pointer.
  const lr = $('list').getBoundingClientRect(), cr0 = $('gl').getBoundingClientRect(), dead = window.innerWidth > 860 && mx < lr.right - cr0.left + 16 && my < lr.bottom - cr0.top + 16;
  const roam = false;          // the pointer no longer chooses a show: a show gathers only when it is chosen from the list
  // Which show is in focus, and how far it should gather. On a trip it is the destination, gathering just before arrival.
  // With the mouse on the canvas it is the show nearest the pointer: the closer the pointer, the more of it gathers; move away and it dissolves.
  if (!roam && !travel && !planned && cur !== picked) focusOn(picked);          // with the pointer off the canvas only a picked show stays highlighted; on the home view that is none
  let focus = cur, want = cur ? 1 : 0;
  // On a trip the destination does not wait for arrival: soon after setting off, a first wave of particles on screen is called toward it and sweeps ahead
  // in long arcs, so the move reads as a current carrying you there. The rest gather as the view arrives.
  if (travel || planned) { const u = travel ? (now - travel.t0) / travel.dur : 0; want = u > 0.7 ? 1 : u > 0.06 ? LEAD : 0; }
  else if (roam) {
    let best = null, bd = 1e9; for (const q of SHOWS) { const [qx, qy] = place(q), d = Math.hypot((qx - mx) * 0.8, qy - my); if (d < bd) { bd = d; best = q; } }
    if (bd < 760) { focus = best; const u = Math.min(1, Math.max(0, (bd - 300) / 460)); want = 1 - u * u * (3 - 2 * u); focusOn(best); } else { focusOn(picked); focus = picked; want = picked ? 1 : 0; }          // far from every show, nothing is highlighted unless one was picked
  }
  if (focus && !focus.noModel && !focus.m && !focus.mp) loadModel(focus).catch(() => { $('note').textContent = 'This model did not load. Choose the show again to retry.'; });
  if (mshow !== focus || !t3) { formTo = 0; if (form < 0.04 && (!leaving || lineA < 0.06)) { leaving = false; if (focus && focus.m) bind(focus); else if (!focus && t3) release(); } } else formTo = wallOn && !wallHold ? 0 : want;          // while the photo wall is up, the model lets go
  const going = mshow !== focus || !t3; dissolve = going && !reduced;   /* the drawing on screen is being left, for another show or for the start */
  form = formTo > form ? Math.min(formTo, form + dt * 0.42) : Math.max(formTo, form - dt * (going ? 1.25 : 0.8));
  if (reduced) form = formTo;
  const mm = mshow && mshow.m ? modelMatrix(mshow, now) : null;
  step(dt, now, mm);
  lineA += ((going ? form : Math.max(0, (form - 0.7) / 0.3)) - lineA) * Math.min(1, dt * (going ? 7 : 1.6));   /* on the way out the lines fade in step with the grains letting go, so lines and grains dissolve together */ boost += ((t3 ? 1.6 + 8.4 * form : 1.6) - boost) * Math.min(1, dt * 0.8);

  gl.bindBuffer(gl.ARRAY_BUFFER, posBuf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, posArr);
  gl.bindBuffer(gl.ARRAY_BUFFER, colBuf); gl.bufferSubData(gl.ARRAY_BUFFER, 0, colArr);
  const points = (size, gain, mono, os, side) => {
    gl.useProgram(pprog); gl.enable(gl.BLEND); if (MAXB) gl.blendEquation(gl.FUNC_ADD);
    gl.bindBuffer(gl.ARRAY_BUFFER, posBuf); gl.enableVertexAttribArray(ploc.p); gl.vertexAttribPointer(ploc.p, 3, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ARRAY_BUFFER, seedBuf); gl.enableVertexAttribArray(ploc.sd); gl.vertexAttribPointer(ploc.sd, 1, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ARRAY_BUFFER, colBuf); gl.enableVertexAttribArray(ploc.c); gl.vertexAttribPointer(ploc.c, 3, gl.FLOAT, false, 0, 0);
    gl.uniform2f(ploc.res, W, H); gl.uniform1f(ploc.size, size); gl.uniform1f(ploc.gain, gain); gl.uniform1f(ploc.mono, mono); gl.uniform1f(ploc.os, os || 0); gl.uniform1f(ploc.side, side || 0); gl.uniform1i(ploc.occ, 2); gl.uniform2f(ploc.fres, $('gl').width, $('gl').height);
    gl.drawArrays(gl.POINTS, 0, NA);
    for (const k of ['p', 'sd', 'c']) gl.disableVertexAttribArray(ploc[k]);
  };
  // 1. hidden picture: how thickly particles lie over each part of the screen. Evenly spread, they uncover almost nothing.
  gl.bindFramebuffer(gl.FRAMEBUFFER, fbo); gl.viewport(0, 0, fw, fh); gl.clear(gl.COLOR_BUFFER_BIT);
  const even = NA / ((W + 120) * (H + 120)) * Math.PI * BLOB * BLOB / 4 * 0.2;
  points(BLOB * dpr / 2, (HF ? 0.1 : 0.14) / even, 1);
  // 1b. second hidden picture: the solid faces of the focused model, so particles behind it can be hidden where a face covers them
  gl.bindFramebuffer(gl.FRAMEBUFFER, ofbo); gl.clear(gl.COLOR_BUFFER_BIT);
  const solid = mm && mshow.m.obuf && form > 0.02;
  if (solid) {
    gl.useProgram(oprog); gl.disable(gl.BLEND); gl.bindBuffer(gl.ARRAY_BUFFER, mshow.m.obuf); gl.enableVertexAttribArray(oloc.p); gl.vertexAttribPointer(oloc.p, 3, gl.FLOAT, false, 0, 0);
    gl.uniformMatrix4fv(oloc.m, false, new Float32Array(mm.m)); gl.drawArrays(gl.TRIANGLES, 0, mshow.m.on); gl.disableVertexAttribArray(oloc.p);
  }
  gl.activeTexture(gl.TEXTURE2); gl.bindTexture(gl.TEXTURE_2D, otex); gl.activeTexture(gl.TEXTURE0);
  gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, $('gl').width, $('gl').height); gl.clear(gl.COLOR_BUFFER_BIT);

  // 1c. the gas, under everything: it glows where the particles are thick and stays dark in the gaps between the clouds
  if (GAS > 0) { const e = Math.min(1, dt * 0.9); for (let k = 0; k < 6; k++) gasNow[k] += (gasTo[k] - gasNow[k]) * e;
    gl.useProgram(gprog); gl.enable(gl.BLEND); if (MAXB) gl.blendEquation(gl.FUNC_ADD); gl.blendFunc(gl.ONE, gl.ONE);
    gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf); gl.enableVertexAttribArray(gloc.q); gl.vertexAttribPointer(gloc.q, 2, gl.FLOAT, false, 0, 0);
    gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, ftex); gl.activeTexture(gl.TEXTURE0);
    gl.uniform1i(gloc.mask, 1); gl.uniform1i(gloc.occ, 2); gl.uniform2f(gloc.fres, $('gl').width, $('gl').height);
    gl.uniform3f(gloc.deep, gasNow[0], gasNow[1], gasNow[2]); gl.uniform3f(gloc.pale, gasNow[3], gasNow[4], gasNow[5]);
    gl.uniform1i(gloc.nz, 3); gl.uniform2f(gloc.off, (camX * 0.55 * dpr) % (STILE * dpr * 64), (-camY * 0.55 * dpr) % (STILE * dpr * 64)); gl.uniform1f(gloc.t, reduced ? 0 : (now / 1000) % 3600); gl.uniform1f(gloc.sc, 1 / (STILE * dpr));
    gl.uniform1f(gloc.k, GAS * SMOKE_GAIN * (1 - 0.6 * form)); gl.uniform1f(gloc.os, solid ? Math.min(1, form * 1.4) : 0);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); gl.disableVertexAttribArray(gloc.q); }

  // 2. the particles at the back, hidden where a solid face of the focused model covers them
  points(3.2 * dpr, 0.8, 0, solid ? Math.min(1, form * 1.4) : 0, -1);

  // 3. photos, each shown only where particles have gathered. A photo that is showing covers the back particles behind it.
  gl.useProgram(qprog); gl.enable(gl.BLEND); if (MAXB) gl.blendEquation(gl.FUNC_ADD); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf); gl.enableVertexAttribArray(qloc.q); gl.vertexAttribPointer(qloc.q, 2, gl.FLOAT, false, 0, 0);
  gl.uniform2f(qloc.res, W, H); gl.uniform2f(qloc.fres, $('gl').width, $('gl').height); gl.uniform1f(qloc.boost, boost); gl.uniform1i(qloc.tex, 0); gl.uniform1i(qloc.mask, 1);
  gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, ftex); gl.activeTexture(gl.TEXTURE0);
  for (const s of SHOWS) {
    const [sx, sy] = place(s), near = !skipped(s) && sx > -2200 && sx < W + 2200 && sy > -1600 && sy < H + 1600;
    if (near && s.ph.length) loadPhotos(s);
    if (near && !s.noModel && !s.m && !s.mp && loading < 2) loadModel(s).catch(() => {});          // fetch a show's model as the view comes near it
    if (!near) continue;
    for (const p of s.ph) {
      const x = p.cx - s.x + sx - p.w / 2, y = p.cy - s.y + sy - p.h / 2; if (!p.ready || x > W || y > H || x + p.w < 0 || y + p.h < 0) continue;
      gl.bindTexture(gl.TEXTURE_2D, p.tex); gl.uniform4f(qloc.rect, x, y, p.w, p.h); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    }
  }
  gl.disableVertexAttribArray(qloc.q); gl.blendFunc(gl.ONE, gl.ONE);

  // 4. the particles at the front, which pass over photos and model alike
  points(3.2 * dpr, 0.8, 0, 0, 1);

  // 5. every show's stage sits at its spot as a loose cloud of particles over a faint trace of its lines, so the view passes over stages as it travels;
  //    the chosen one comes up to full, sharp lines once particles have settled on it
  const seen = [];
  for (const s of SHOWS) {
    if (!s.m || skipped(s)) continue; const [sx, sy] = place(s); if (sx < -1100 || sx > W + 1100 || sy < -800 || sy > H + 800) continue;
    s.m.h += (1 - s.m.h) * Math.min(1, dt * 0.5); seen.push([s, s === mshow ? mm : modelMatrix(s, now)]);
  }
  gl.useProgram(hprog); gl.enable(gl.BLEND); if (MAXB) gl.blendEquation(gl.FUNC_ADD);
  for (const k of ['p', 'c', 'sd']) gl.enableVertexAttribArray(hloc[k]);
  gl.uniform1f(hloc.t, reduced ? 0 : now / 1000); gl.uniform1f(hloc.size, 3.4 * dpr);
  for (const [s, q] of seen) {
    const al = 0.6 * s.m.h * (s === mshow ? 1 - lineA : 1); if (al < 0.01) continue;
    gl.bindBuffer(gl.ARRAY_BUFFER, s.m.hbuf); gl.vertexAttribPointer(hloc.p, 3, gl.FLOAT, false, 28, 0); gl.vertexAttribPointer(hloc.c, 3, gl.FLOAT, false, 28, 12); gl.vertexAttribPointer(hloc.sd, 1, gl.FLOAT, false, 28, 24);
    gl.uniformMatrix4fv(hloc.m, false, new Float32Array(q.m)); gl.uniform3fv(hloc.ctr, new Float32Array(s.t)); gl.uniform1f(hloc.fr, s.r); gl.uniform1f(hloc.amp, s.r * 0.045); gl.uniform1f(hloc.a, al);
    gl.drawArrays(gl.POINTS, 0, HN);
  }
  for (const k of ['p', 'c', 'sd']) gl.disableVertexAttribArray(hloc[k]);
  gl.useProgram(lprog); if (MAXB) gl.blendEquation(MAXB.MAX_EXT);
  gl.enableVertexAttribArray(lloc.p); gl.enableVertexAttribArray(lloc.c);
  for (const [s, q] of seen) {
    if (s !== mshow || lineA < 0.01) continue;          // only the focused model draws its lines; drawing every passing stage's full line set was costly
    { const hide = wallOn || now < linesBackAt; wallK += ((hide ? 1 : 0) - wallK) * Math.min(1, dt * (hide ? 3.2 : 0.9)); } const al = (going ? Math.sqrt(lineA) : lineA * lineA) * (1 - wallK) * (1 - wallK);   /* on the way out the lines hold on while most grains are still in place, and go as the last ones leave */          // the drawn lines fade as the photos take over
    if (al < 0.004) continue;
    gl.bindBuffer(gl.ARRAY_BUFFER, s.m.buf); gl.vertexAttribPointer(lloc.p, 3, gl.FLOAT, false, 24, 0); gl.vertexAttribPointer(lloc.c, 3, gl.FLOAT, false, 24, 12);
    gl.uniformMatrix4fv(lloc.m, false, new Float32Array(q.m)); gl.uniform3fv(lloc.eye, new Float32Array(q.eye)); gl.uniform1f(lloc.r, q.dist); gl.uniform1f(lloc.a, al);
    gl.uniform3fv(lloc.ctr, new Float32Array(s.t)); gl.uniform1f(lloc.fr, s.r);          // lines far from the stage fade out
    gl.drawArrays(gl.LINES, 0, s.m.count);
  }
  gl.disableVertexAttribArray(lloc.p); gl.disableVertexAttribArray(lloc.c);
  // Keep it smooth: every second, if frames are arriving late, retire a fifth of the particles; if there is time to spare, bring some back.
  fAcc += raw; cAcc += performance.now() - c0; fN++;
  if (fN >= 45) { const f = fAcc / fN, c = cAcc / fN; if (f > 21 && raw < 200) NA = Math.max(14000, Math.floor(NA * 0.8)); else if (f < 17.6 && c < 7 && NA < NP) NA = Math.min(NP, Math.floor(NA * 1.12)); fAcc = cAcc = fN = 0; }
}

/* ---------- shows, list, title ---------- */
function buildList() {
  // A ledger: each artist named once, a thin rule between artists, then one line per project with its year in a column of its own.
  const nav = $('list'), ml = $('mlist'); nav.textContent = ''; ml.textContent = '';
  let group = null;          // phone list: one row per artist that opens to its shows
  let last = null;
  for (const s of SHOWS) {
    const m = /^(.*?)(?:\s*-\s*)?((?:19|20)\d\d(?:\s*\/\s*(?:19|20)\d\d)?)$/.exec(s.title);          // a year, or "2023 / 2024", at the end of the name
    let name = (m ? m[1] : s.title).replace(/[\s-]+$/, '') || s.title; const year = m ? m[2] : '';
    if (name.indexOf(s.artist + ' ') === 0) name = name.slice(s.artist.length + 1);          // "Jay-Z 30 Tour" under Jay-Z reads "30 Tour"
    const b = document.createElement('button'); b.type = 'button'; b.dataset.id = s.id; b.setAttribute('aria-label', s.artist + ', ' + s.title);
    if (s.artist !== last) b.className = 'first';
    for (const [cls, text] of [['a', s.artist !== last ? s.artist : ''], ['p', name], ['y', year]]) { const sp = document.createElement('span'); sp.className = cls; sp.textContent = text; b.appendChild(sp); }
    b.addEventListener('click', () => open(s.id)); nav.appendChild(b); last = s.artist;
    if (s.artist !== group?.artist) {
      const head = document.createElement('button'), box = document.createElement('div'); head.type = 'button'; head.className = 'art'; head.setAttribute('aria-expanded', 'false'); box.className = 'shows';
      const nm = document.createElement('span'), ct = document.createElement('i'); nm.textContent = s.artist; head.append(nm, ct); ml.append(head, box);
      const g = group = { artist: s.artist, head, box, ct, ids: [] };
      // an artist with one show goes straight to it; otherwise the row opens and closes, one artist at a time
      head.addEventListener('click', () => { if (g.ids.length === 1) return open(g.ids[0]); const was = head.getAttribute('aria-expanded') === 'true'; ml.querySelectorAll('.art').forEach((h) => h.setAttribute('aria-expanded', 'false')); head.setAttribute('aria-expanded', was ? 'false' : 'true'); });
    }
    { const r = document.createElement('button'), a = document.createElement('span'), y = document.createElement('span'); r.type = 'button'; r.dataset.id = s.id; a.textContent = name; y.textContent = year; r.append(a, y); r.addEventListener('click', () => open(s.id)); group.box.appendChild(r); group.ids.push(s.id); group.ct.textContent = group.ids.length; }
  }
  $('backBtn').addEventListener('click', home);
  $('photosBtn').addEventListener('click', () => setWall(true)); $('modelBtn').addEventListener('click', () => setWall(false)); window.addEventListener('resize', layWall);
  fitList(); window.addEventListener('resize', fitList);
}

function fitList() {
  // The whole list shows at once, with no scrolling: the rows share out whatever height the window has.
  const nav = $('list'), n = nav.children.length, g = nav.querySelectorAll('.first').length - 1; if (!n) return;
  const avail = nav.clientHeight - 4, row = Math.max(13, Math.min(27, (avail - g * 9) / n));
  nav.style.setProperty('--row', row.toFixed(2) + 'px'); nav.style.setProperty('--rowfont', Math.max(9, Math.min(12.5, row * 0.56)).toFixed(2) + 'px');
}

function mark(show) {
  document.querySelectorAll('#list button').forEach((b) => b.setAttribute('aria-current', show && b.dataset.id === show.id ? 'true' : 'false'));
  document.body.classList.toggle('show', !!show); document.body.classList.toggle('hasphotos', !!(show && show.photos.length));          // on a phone the artist list gives way to the show, with a way back
  $('tArtist').textContent = show ? show.artist : '\u00a0'; $('tSub').textContent = show ? show.title : '\u00a0'; $('tRole').textContent = show && show.role ? show.role.split(/\s*,\s*/).join(' \u00b7 ') : ''; /* his roles on the show, on their own line */
  // credit whoever took the show's photos, by name, under the show's title
  const who = show ? [...new Set(show.photos.map((p) => p.credit).filter(Boolean))] : [], tc = $('tCredit');
  tc.hidden = !who.length; tc.textContent = who.length ? (show.photos.length > 1 ? 'Photos: ' : 'Photo: ') + who.join(', ') : '';          // a quiet line in the corner of the page
  $('note').textContent = show && show.noModel ? 'Drawing to come' : '';          // a show that is listed but has no drawing yet says so
}

function home() {
  // let go of the current show; the canvas stays where it is
  setWall(false, true); loadToken++; planned = null; travel = null; picked = null; if (cur) focusOn(null); else mark(null);
  try { if (location.hash) history.replaceState(null, '', location.pathname + location.search); } catch (e) { /* hash is a convenience only */ }
}

function open(id) {
  const show = SHOWS.find((s) => s.id === id); if (!show) return home();
  if (picked !== show) setWall(false, true);          // a new show starts on its model
  if (mshow && mshow !== show && t3) leaving = true;          // the old model's particles let go where they are and stay in view; only its drawn lines ride away, fading
  ++loadToken; clearTimeout(hoverT); picked = show; travel = null; focusOn(show);                     // the world takes the new show's tint at once; the old model starts to dissolve
  try { if (location.hash.slice(1) !== show.id) history[location.hash ? 'replaceState' : 'pushState'](null, '', '#' + show.id); } catch (e) { /* hash is a convenience only */ }          // from the list, the phone's own Back returns to the list
  if (!gl) return;
  planned = show; departAt = performance.now() + (reduced ? 0 : 300);          // the view sets off almost at once
}

/* ---------- the photo wall ---------- */
// A show with photos gets a Model / Photos switch. Photos lets the model dissolve and shows a clean wall of up to six photos,
// picked at random from the show's set on each visit, so the page is a little different every time.
function picks(show) {
  if (!show.pick) { const idx = show.photos.map((_, i) => i); for (let i = idx.length - 1; i > 0; i--) { const k = Math.floor(Math.random() * (i + 1)); [idx[i], idx[k]] = [idx[k], idx[i]]; } show.pick = idx.slice(0, WALL_N); }
  return show.pick;
}
function layWall() {
  // Rows of photos justified to the box: every way of splitting the photos into up to three rows is tried, and the one that fills the box best wins.
  const box = $('wall'), show = picked; if (!show || !wallOn) return;
  const set = picks(show), n = set.length, BW = box.clientWidth, BH = box.clientHeight, G = 8, ar = set.map((i) => show.photos[i].w / show.photos[i].h);
  let best = null;
  const tryRows = (rows) => {
    const hs = rows.map((r) => (BW - G * (r.length - 1)) / r.reduce((t, k) => t + ar[k], 0)); let tot = hs.reduce((t, h) => t + h, 0) + G * (rows.length - 1);
    const sc = Math.min(1, BH / tot), area = rows.reduce((t, r, q) => t + r.reduce((u, k) => u + ar[k] * hs[q] * sc * hs[q] * sc, 0), 0);
    const even = Math.min(...hs) / Math.max(...hs);          // rows of similar height look calmer
    if (!best || area * (0.6 + 0.4 * even) > best.score) best = { rows, hs, sc, score: area * (0.6 + 0.4 * even) };
  };
  const all = [...Array(n).keys()];
  for (let a = 1; a <= n; a++) { tryRows([all.slice(0, a), all.slice(a)].filter((r) => r.length)); for (let b = a + 1; b < n; b++) tryRows([all.slice(0, a), all.slice(a, b), all.slice(b)]); }
  const { rows, hs, sc } = best, H = rows.reduce((t, r, q) => t + hs[q] * sc, 0) + G * (rows.length - 1); let y = Math.max(0, (BH - H) / 2);
  rows.forEach((r, q) => { const h = hs[q] * sc, w = r.reduce((t, k) => t + ar[k] * h, 0) + G * (r.length - 1); let x = (BW - w) / 2; for (const k of r) { const b = box.children[k]; b.style.left = x + 'px'; b.style.top = y + 'px'; b.style.width = ar[k] * h + 'px'; b.style.height = h + 'px'; x += ar[k] * h + G; } y += h + G; });
}
function setWall(on, instant) {
  // Model -> Photos: the particles on the model's lines let go and pool where each photo is about to be; the photos then come up through them
  // and the particles drift off. Photos -> Model: the photos fade slowly while the model gathers again out of the drifting particles.
  const show = picked, box = $('wall'), was = wallOn, want = !!(on && show && show.photos.length);
  wallTimers.forEach(clearTimeout); wallTimers = []; if (instant) linesBackAt = 0; const later = (f, ms) => wallTimers.push(setTimeout(f, reduced || instant ? 0 : ms));
  $('photosBtn').setAttribute('aria-pressed', want ? 'true' : 'false'); $('modelBtn').setAttribute('aria-pressed', want ? 'false' : 'true');
  if (want === was && !instant) return;
  const spots = () => {          // one spot per model particle, somewhere inside one of the photos, bigger photos getting more
    const rs = [...box.children].map((b) => b.getBoundingClientRect()), areas = rs.map((r) => r.width * r.height), sum = areas.reduce((a, b) => a + b, 0); if (!rs.length || !sum) return false;
    if (!wtx) { wtx = new Float32Array(NP); wty = new Float32Array(NP); }
    for (let i = 0; i < NP; i++) { if (st[i] !== 1) continue; let u = Math.random() * sum, k = 0; while (k < areas.length - 1 && u > areas[k]) { u -= areas[k]; k++; } wtx[i] = rs[k].left + Math.random() * rs[k].width; wty[i] = rs[k].top + Math.random() * rs[k].height; }
    return true;
  };
  if (want) {
    wallOn = true; document.body.classList.add('wall'); box.textContent = '';
    picks(show).forEach((pi, k) => {
      const b = document.createElement('button'), im = document.createElement('img'); b.type = 'button'; b.setAttribute('aria-label', 'Photo ' + (k + 1) + (show.photos[pi].credit ? ', by ' + show.photos[pi].credit : '')); im.alt = ''; im.decoding = 'async'; im.src = src(show, pi, false);
      b.appendChild(im); b.addEventListener('click', () => openPhoto(show, k)); box.appendChild(b); later(() => b.classList.add('in'), 1800 + k * 120);          // each photo comes up once particles have pooled on its spot
    });
    layWall();
    wallHold = wallGather = !reduced && !instant && mshow === show && form > 0.5 && spots();          // hold the particles together while they cross over
    later(() => { wallHold = false; }, 3100);          // then let them drift off; the photos now cover where they were
  } else {
    [...box.children].forEach((b) => b.classList.remove('in'));          // photos fade out
    wallGather = false; linesBackAt = 0;          // nothing is placed or jumped: as the photos thin out, drifting particles are drawn back onto the lines a few at a time, the same way a model first forms
    wallOn = false; later(() => { if (!wallOn) { document.body.classList.remove('wall'); box.textContent = ''; wallHold = false; } }, 1700);
  }
}

/* ---------- full-screen photo ---------- */
function openPhoto(show, i) {
  if (!show || !show.photos.length) return;
  const set = picks(show); lbShow = show; lbIndex = (i + set.length) % set.length; lastFocus = document.activeElement; const pi = set[lbIndex];          // i counts along the photos on the wall
  $('lbImg').src = src(show, pi, false); $('lbImg').alt = show.artist + ' ' + show.title + ', photo ' + (lbIndex + 1);
  $('lbCount').textContent = String(lbIndex + 1).padStart(2, '0') + ' / ' + String(set.length).padStart(2, '0');
  $('lbCredit').textContent = show.photos[pi].credit ? 'Photo: ' + show.photos[pi].credit : '';
  $('lb').classList.add('open'); $('lbClose').focus();
}
function closePhoto() { $('lb').classList.remove('open'); $('lbImg').removeAttribute('src'); if (lastFocus && lastFocus.focus) lastFocus.focus(); }

function photoAt(x, y) {
  const wx = x - viewX() + camX, wy = y - H / 2 + camY;
  for (const s of SHOWS) for (const p of s.ph) if (Math.abs(wx - p.cx) < p.w / 2 && Math.abs(wy - p.cy) < p.h / 2) return [s, p.i];
  return null;
}

/* ---------- input ---------- */
function tick() {
  const now = new Date(); let t;
  try { t = now.toLocaleTimeString('en-GB', { timeZone: 'America/New_York', hour12: false }); } catch (e) { t = now.toTimeString().slice(0, 8); }
  $('clock').textContent = t + '.' + String(now.getMilliseconds()).padStart(3, '0');
}

async function start() {
  tick(); setInterval(tick, reduced ? 1000 : 41);
  if (!initGL()) { $('note').textContent = 'This browser cannot draw the particle canvas.'; gl = null; }
  try { const r = await fetch('data/index.json'); SHOWS = await r.json(); }
  catch (e) { $('note').textContent = 'The show list did not load. Reload the page to try again.'; return; }
  if (gl) resize();
  buildList(); layout();
  camX = camTX = SHOWS.reduce((q, v) => q + v.x, 0) / SHOWS.length; camY = camTY = SHOWS.reduce((q, v) => q + v.y, 0) / SHOWS.length;
  if (gl) seedParticles();
  const c = $('gl'), at = (e) => { const r = c.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  window.addEventListener('pointermove', (e) => {
    [mx, my] = at(e); mOn = e.pointerType !== 'touch' || touching; mOver = e.target === c;
    if (drag) { const ddx = e.clientX - drag.x, ddy = e.clientY - drag.y; drag.x = e.clientX; drag.y = e.clientY; drag.moved += Math.abs(ddx) + Math.abs(ddy); camTX -= ddx; camTY -= ddy; camX -= ddx; camY -= ddy; flowX -= ddx; flowY -= ddy; for (let i = 0; i < NP; i++) { const dep = st[i] === 0 ? 0.3 + 0.7 * sd[i] : 1; px[i] += ddx * dep; py[i] += ddy * dep; } }
  }, { passive: true });
  // A finger is a pointer, not a drag: touching and sliding steers the orbit and brushes the particles, exactly as moving a mouse does, and never moves the view.
  c.addEventListener('pointerdown', (e) => { if (e.pointerType === 'touch') { [mx, my] = at(e); lmx = mx; lmy = my; mOn = true; mOver = true; touching = true; c.setPointerCapture(e.pointerId); return; } travel = null; planned = null; drag = { x: e.clientX, y: e.clientY, moved: 0 }; c.setPointerCapture(e.pointerId); });
  const up = (e) => { if (drag && drag.moved < 6) { const [x, y] = at(e), hit = photoAt(x, y); if (hit) openPhoto(hit[0], hit[1]); } drag = null; if (e.pointerType === 'touch') { mOn = false; touching = false; } };
  c.addEventListener('pointerup', up); c.addEventListener('pointercancel', (e) => { drag = null; if (e.pointerType === 'touch') { mOn = false; touching = false; } });
  document.addEventListener('pointerleave', () => { mOn = false; });
  c.addEventListener('wheel', (e) => { e.preventDefault(); travel = null; planned = null; camTX += e.deltaX; camTY += e.deltaY; }, { passive: false });
  $('homeBtn').addEventListener('click', home);
  $('lbClose').addEventListener('click', closePhoto); $('lbPrev').addEventListener('click', () => openPhoto(lbShow, lbIndex - 1)); $('lbNext').addEventListener('click', () => openPhoto(lbShow, lbIndex + 1));
  $('lb').addEventListener('click', (e) => { if (e.target === $('lb')) closePhoto(); });
  document.addEventListener('keydown', (e) => {
    if ($('lb').classList.contains('open')) { if (e.key === 'Escape') closePhoto(); else if (e.key === 'ArrowLeft') openPhoto(lbShow, lbIndex - 1); else if (e.key === 'ArrowRight') openPhoto(lbShow, lbIndex + 1); }
    else if (e.key === 'Escape' && cur) home();
  });
  window.addEventListener('hashchange', () => { const id = location.hash.slice(1); if (id && (!cur || cur.id !== id) && SHOWS.some((s) => s.id === id)) open(id); else if (!id && cur) home(); });
  if (gl) requestAnimationFrame(frame);
  const first = location.hash.slice(1);
  if (SHOWS.some((s) => s.id === first)) { const s = SHOWS.find((q) => q.id === first); camX = camTX = s.x; camY = camTY = s.y; open(first); } else mark(null);
}
start();

/* The second role line works like an old airport flip board. Every few seconds it changes to the next role: each letter flips forward through the alphabet
   until it reaches the one it needs, starting from the left, so the new word rattles into place. The line is always 18 letters wide, the width of TECHNICAL DIRECTOR. */
(function () {
  const el = document.getElementById('flip'); if (!el) return;
  const ROLES = ['PRODUCTION DESIGN', 'LIGHTING DESIGN', 'SHOW DIRECTION'], SET = ' ABCDEFGHIJKLMNOPQRSTUVWXYZ', N = 18, HOLD = 3600, TICK = 45;
  let cur = ROLES[0].padEnd(N).split(''), k = 0;
  el.textContent = cur.join('');
  if (reduced) { setInterval(() => { k = (k + 1) % ROLES.length; el.textContent = ROLES[k].padEnd(N); }, 6000); return; }   /* reduced motion: the role simply changes, with no flipping */
  function next() {
    k = (k + 1) % ROLES.length; const to = ROLES[k].padEnd(N).split(''); let step = 0;
    const t = setInterval(() => {
      let busy = false;
      for (let i = 0; i < N; i++) { if (cur[i] === to[i]) continue; busy = true; if (step >= i) cur[i] = SET[(SET.indexOf(cur[i]) + 1) % SET.length]; }
      step++; el.textContent = cur.join('');
      if (!busy) { clearInterval(t); setTimeout(next, HOLD); }
    }, TICK);
  }
  setTimeout(next, HOLD);
})();

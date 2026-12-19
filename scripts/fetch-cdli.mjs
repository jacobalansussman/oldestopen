#!/usr/bin/env node
// Download the current CDLI transliteration (C-ATF) of every CDLI artifact (P-number) named in the catalog.
//
//   node scripts/fetch-cdli.mjs [--store DIR] [--force] [P254790 ...]
//
// Files go to <store>/raw/cdli/: P123456.atf (when CDLI has a transliteration), P123456.json (catalogue
// metadata) and index.json (one record per P-number: inscription id, line count, sha256, or why there is no text).
// <store> defaults to $OLDESTOPEN_STORE or /Volumes/PaperLabResearch/oldestopen.
// CDLI terms of use: transliterations "may be freely copied, aggregated and re-used according to common and fair
// academic practice", crediting CDLI and https://cdli.earth (https://cdli.earth/terms-of-use).
import { mkdirSync, writeFileSync, readFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
import { loadAll } from './lib.mjs';

const args = process.argv.slice(2);
const opt = (name) => { const i = args.indexOf(name); return i >= 0 ? args.splice(i, 2)[1] : null; };
const flag = (name) => { const i = args.indexOf(name); return i >= 0 ? (args.splice(i, 1), true) : false; };
const STORE = opt('--store') || process.env.OLDESTOPEN_STORE || '/Volumes/PaperLabResearch/oldestopen';
const FORCE = flag('--force');
const OUT = join(STORE, 'raw', 'cdli');
mkdirSync(OUT, { recursive: true });

let pnums = args.filter((a) => /^P\d{6}$/.test(a));
const EXPLICIT = pnums.length > 0; // explicit runs (from agents, possibly in parallel) never rewrite index.json
if (!pnums.length) {
  const set = new Set();
  for (const c of loadAll().catalog) for (const p of JSON.stringify(c.data).match(/\bP\d{6}\b/g) || []) set.add(p);
  pnums = [...set].sort();
}

const indexPath = join(OUT, 'index.json');
const index = existsSync(indexPath) ? JSON.parse(readFileSync(indexPath, 'utf8')) : {};
// Per-P-number records (<P>.record.json) are authoritative; index.json is rebuilt from them on full runs.
for (const p of pnums) { const r = join(OUT, `${p}.record.json`); if (existsSync(r)) index[p] = JSON.parse(readFileSync(r, 'utf8')); }
const saveIndex = () => { if (!EXPLICIT) writeFileSync(indexPath, JSON.stringify(index, null, 1)); };
const sha = (s) => createHash('sha256').update(s).digest('hex');
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function get(url, accept) {
  for (let attempt = 1; ; attempt++) {
    try {
      const res = await fetch(url, { headers: accept ? { Accept: accept } : {}, redirect: 'manual' });
      if (res.status === 200 || res.status === 404 || res.status === 302 || attempt >= 4) return res;
    } catch (e) { if (attempt >= 4) throw e; }
    await sleep(2000 * attempt);
  }
}

async function one(p) {
  if (!FORCE && index[p] && index[p].status !== 'error') return;
  const n = String(Number(p.slice(1)));
  const rec = { pnum: p, page: `https://cdli.earth/${p}`, retrieved: new Date().toISOString().slice(0, 10) };
  try {
    const page = await get(`https://cdli.earth/artifacts/${n}`);
    if (page.status !== 200) { index[p] = { ...rec, status: 'no-artifact', http: page.status }; return; }
    const html = await page.text();
    const t = html.match(/<title>\s*([^<]*?)\s*-\s*Cuneiform Digital Library Initiative/);
    rec.designation = t ? t[1].replace(/&amp;/g, '&').replace(/&#039;/g, "'") : null;
    const meta = await get(`https://cdli.earth/artifacts/${n}/json`);
    if (meta.status === 200) writeFileSync(join(OUT, `${p}.json`), await meta.text());
    const m = html.match(/\/inscriptions\/(\d+)\/atf/);
    if (!m) { index[p] = { ...rec, status: 'no-transliteration' }; return; }
    rec.inscription = Number(m[1]);
    rec.atf_url = `https://cdli.earth/inscriptions/${m[1]}/atf`;
    const atf = await get(rec.atf_url);
    const body = atf.status === 200 ? await atf.text() : '';
    if (!body.includes('&P')) { index[p] = { ...rec, status: 'error', http: atf.status }; return; }
    writeFileSync(join(OUT, `${p}.atf`), body);
    const lines = body.split('\n').filter((l) => /^\d+'?\.\s/.test(l));
    index[p] = { ...rec, status: 'ok', text_lines: lines.length,
      translation: /^#tr\./m.test(body), sha256: sha(body), bytes: Buffer.byteLength(body) };
  } catch (e) {
    index[p] = { ...rec, status: 'error', error: String(e).slice(0, 200) };
  }
}

const CONC = 4;
let i = 0, done = 0;
await Promise.all(Array.from({ length: CONC }, async () => {
  while (i < pnums.length) {
    const p = pnums[i++];
    await one(p);
    if (index[p]) writeFileSync(join(OUT, `${p}.record.json`), JSON.stringify(index[p], null, 1));
    if (++done % 25 === 0) { saveIndex(); process.stderr.write(`${done}/${pnums.length}\n`); }
    await sleep(250);
  }
}));
saveIndex();
const tally = {};
for (const p of pnums) tally[index[p]?.status] = (tally[index[p]?.status] || 0) + 1;
console.log(`${pnums.length} P-numbers:`, tally);
if (EXPLICIT) for (const p of pnums) console.log(`${p}: ${index[p]?.status}${index[p]?.designation ? ` (${index[p].designation})` : ''}`);

#!/usr/bin/env node
// corpus/ tooling (format: docs/CORPUS.md).
//
//   node scripts/corpus.mjs check [ids|paths...] [--fill] [--quiet]
//        Validate corpus/<slice>/<id>/SOURCE.yaml. --fill writes sha256/bytes for listed files first.
//   node scripts/corpus.mjs stats [--md] [--json]
//        Collection status per region, from SOURCE.yaml files (catalog entries without a folder count as pending).
//   node scripts/corpus.mjs lookup <catalog-id>
//        The CDLI P-numbers a catalog entry mentions, and which have an open transliteration (CDLI and/or ORACC).
//   node scripts/corpus.mjs find-tablet "<museum number or designation>" [...]
//        Search the CDLI catalogue (2022 dump) and the ORACC catalogues for matching P-numbers.
//   node scripts/corpus.mjs import-cuneiform <catalog-id> P123456 [P...]
//        Copy the ORACC and CDLI transliterations of these CDLI artifacts from the store (scripts/oracc-extract.mjs,
//        scripts/fetch-cdli.mjs) into corpus/<slice>/<catalog-id>/ and add them to SOURCE.yaml. P-numbers with no
//        open transliteration are reported and left out.
//
// The store (bulk files that stay out of git) is $OLDESTOPEN_STORE or /Volumes/PaperLabResearch/oldestopen.
import { readFileSync, writeFileSync, existsSync, readdirSync, statSync, mkdirSync, copyFileSync } from 'node:fs';
import { join, relative, resolve, basename, dirname, normalize, isAbsolute } from 'node:path';
import { createHash } from 'node:crypto';
import { parse, stringify } from 'yaml';
import { ROOT, loadAll } from './lib.mjs';

export const CORPUS_DIR = join(ROOT, 'corpus');
export const STORE = process.env.OLDESTOPEN_STORE || '/Volumes/PaperLabResearch/oldestopen';
const MAX_REPO_FILE = 25 * 1024 * 1024;

export const CORPUS_ENUMS = {
  status: ['collected', 'partial', 'testimonia', 'scan-only', 'link-only', 'not-digitized', 'no-text'],
  content: ['text', 'transliteration', 'translation', 'testimonium', 'scan', 'images', 'raw'],
  coverage: ['complete', 'partial'],
  license_class: ['pd', 'cc0', 'cc-by', 'cc-by-sa', 'cc-by-nc', 'cc-by-nc-sa', 'cc-by-nd', 'cc-by-nc-nd',
    'permissive-terms', 'restricted', 'unknown'],
  link_reason: ['copyright', 'terms', 'not-digitized', 'access-restricted', 'too-large', 'duplicate', 'other'],
};
// Licence classes whose files may be committed to the repo (docs/RULES.md §7).
export const REPO_OK = ['pd', 'cc0', 'cc-by', 'cc-by-sa', 'cc-by-nc', 'cc-by-nc-sa', 'cc-by-nd', 'cc-by-nc-nd',
  'permissive-terms'];
const FILE_KEYS = ['path', 'content', 'language', 'script', 'coverage', 'coverage_note', 'edition', 'edition_year',
  'source_url', 'license', 'license_class', 'license_url', 'retrieved', 'derived_from', 'sha256', 'bytes', 'note'];
const LINK_KEYS = ['citation', 'url', 'content', 'license', 'reason', 'note'];
const TOP_KEYS = ['id', 'status', 'summary', 'files', 'store', 'links', 'notes', 'checked'];

const sha256 = (path) => createHash('sha256').update(readFileSync(path)).digest('hex');
const isStr = (v) => typeof v === 'string' && v.trim().length > 0;
const storeMounted = () => existsSync(STORE);

function catalogIndex() {
  const idx = new Map();
  for (const c of loadAll().catalog) idx.set(c.data.id, { ...c, slice: c.rel.split('/')[1] });
  return idx;
}

function corpusFolders() {
  const out = [];
  if (!existsSync(CORPUS_DIR)) return out;
  for (const slice of readdirSync(CORPUS_DIR)) {
    const sdir = join(CORPUS_DIR, slice);
    if (!statSync(sdir).isDirectory()) continue;
    for (const id of readdirSync(sdir)) {
      const dir = join(sdir, id);
      if (statSync(dir).isDirectory()) out.push({ slice, id, dir });
    }
  }
  return out;
}

function listFiles(dir, base = dir) {
  const out = [];
  for (const f of readdirSync(dir)) {
    if (f === '.DS_Store') continue;
    const p = join(dir, f);
    if (statSync(p).isDirectory()) out.push(...listFiles(p, base));
    else out.push(relative(base, p));
  }
  return out;
}

export function checkFolder({ slice, id, dir }, cat, { fill = false } = {}) {
  const errs = [], warns = [];
  const where = relative(ROOT, dir);
  const E = (m) => errs.push(`${where}: ${m}`), W = (m) => warns.push(`${where}: ${m}`);
  const entry = cat.get(id);
  if (!entry) E(`no catalog entry with id ${id}`);
  else if (entry.slice !== slice) E(`catalog entry ${id} is in slice ${entry.slice}, not ${slice}`);
  const srcPath = join(dir, 'SOURCE.yaml');
  if (!existsSync(srcPath)) { E('SOURCE.yaml missing'); return { errs, warns }; }
  let src;
  try { src = parse(readFileSync(srcPath, 'utf8')); } catch (e) { E(`SOURCE.yaml does not parse: ${e.message.split('\n')[0]}`); return { errs, warns }; }
  if (!src || typeof src !== 'object') { E('SOURCE.yaml is empty'); return { errs, warns }; }
  for (const k of Object.keys(src)) if (!TOP_KEYS.includes(k)) E(`unknown key ${k}`);
  if (src.id !== id) E(`id ${JSON.stringify(src.id)} does not match folder name ${id}`);
  if (!CORPUS_ENUMS.status.includes(src.status)) E(`status must be one of ${CORPUS_ENUMS.status.join(' | ')}`);
  if (!isStr(src.summary) || /^TODO\b/.test(src.summary)) E('summary is required');
  const files = src.files ?? [], store = src.store ?? [], links = src.links ?? [];
  if (!Array.isArray(files) || !Array.isArray(store) || !Array.isArray(links)) { E('files, store and links must be lists'); return { errs, warns }; }
  let changed = false;

  const checkCommon = (f, label) => {
    if (!CORPUS_ENUMS.content.includes(f.content)) E(`${label}: content must be one of ${CORPUS_ENUMS.content.join(' | ')}`);
    if (f.coverage != null && !CORPUS_ENUMS.coverage.includes(f.coverage)) E(`${label}: coverage must be complete | partial`);
    if (!CORPUS_ENUMS.license_class.includes(f.license_class)) E(`${label}: license_class must be one of ${CORPUS_ENUMS.license_class.join(' | ')}`);
    if (!isStr(f.license)) E(`${label}: license is required (as stated by the source)`);
    if (!isStr(f.source_url)) E(`${label}: source_url is required`);
    if (!isStr(f.edition)) E(`${label}: edition is required (the printed or digital edition this text reproduces)`);
    if (!isStr(f.retrieved) || !/^\d{4}-\d{2}-\d{2}$/.test(f.retrieved)) E(`${label}: retrieved must be YYYY-MM-DD`);
    if (f.license_class === 'permissive-terms' && !isStr(f.license_url)) E(`${label}: permissive-terms needs license_url`);
    if (['text', 'transliteration', 'testimonium', 'translation'].includes(f.content)) {
      if (!isStr(f.language)) E(`${label}: language is required`);
      if (!f.coverage) E(`${label}: coverage is required`);
    }
    for (const k of Object.keys(f)) if (!FILE_KEYS.includes(k)) E(`${label}: unknown key ${k}`);
  };
  const checkHash = (f, abs, label) => {
    const actual = sha256(abs), bytes = statSync(abs).size;
    if (fill && (f.sha256 !== actual || f.bytes !== bytes)) { f.sha256 = actual; f.bytes = bytes; changed = true; }
    else if (f.sha256 !== actual) E(`${label}: sha256 does not match the file (run with --fill after changing it)`);
    else if (f.bytes !== bytes) E(`${label}: bytes does not match the file`);
  };

  const listed = new Set();
  files.forEach((f, i) => {
    const label = `files[${i}] ${f?.path ?? ''}`;
    if (!f || !isStr(f.path)) { E(`files[${i}]: path is required`); return; }
    const p = normalize(f.path);
    if (isAbsolute(p) || p.startsWith('..') || p === 'SOURCE.yaml') { E(`${label}: path must be inside the folder`); return; }
    listed.add(p);
    checkCommon(f, label);
    if (f.license_class && !REPO_OK.includes(f.license_class)) E(`${label}: licence class ${f.license_class} may not be committed; keep it under store: in local-only/`);
    if (['scan', 'images'].includes(f.content)) E(`${label}: scans and images go under store:, not in the repo`);
    const abs = join(dir, p);
    if (!existsSync(abs)) { E(`${label}: file not found`); return; }
    if (statSync(abs).size > MAX_REPO_FILE) E(`${label}: larger than 25 MB; keep it under store:`);
    checkHash(f, abs, label);
  });
  for (const f of listFiles(dir)) if (f !== 'SOURCE.yaml' && !listed.has(f)) E(`${f} is not listed in files:`);

  store.forEach((f, i) => {
    const label = `store[${i}] ${f?.path ?? ''}`;
    if (!f || !isStr(f.path)) { E(`store[${i}]: path is required`); return; }
    const p = normalize(f.path);
    if (isAbsolute(p) || p.startsWith('..')) { E(`${label}: path must be relative to the store root`); return; }
    if (!/^(raw|scans|local-only|mirror)\//.test(p)) E(`${label}: path must start with raw/, scans/, local-only/ or mirror/`);
    checkCommon(f, label);
    if (f.license_class && !REPO_OK.includes(f.license_class) && !p.startsWith('local-only/')) E(`${label}: restricted or unknown licence: keep it under local-only/`);
    if (!storeMounted()) { if (!f.sha256) W(`${label}: store not mounted, cannot fill sha256`); return; }
    const abs = join(STORE, p);
    if (!existsSync(abs)) { E(`${label}: not found in the store (${STORE})`); return; }
    if (statSync(abs).isDirectory()) {
      if (fill) { const n = listFiles(abs).length; if (f.bytes !== n) { f.bytes = undefined; } }
      return;
    }
    checkHash(f, abs, label);
  });

  links.forEach((l, i) => {
    const label = `links[${i}]`;
    if (!l || !isStr(l.citation)) E(`${label}: citation is required`);
    if (!CORPUS_ENUMS.link_reason.includes(l?.reason)) E(`${label}: reason must be one of ${CORPUS_ENUMS.link_reason.join(' | ')}`);
    for (const k of Object.keys(l ?? {})) if (!LINK_KEYS.includes(k)) E(`${label}: unknown key ${k}`);
  });

  const texts = [...files, ...store].filter((f) => ['text', 'transliteration'].includes(f.content));
  const s = src.status;
  if ((s === 'collected' || s === 'partial') && !texts.length) E(`status ${s} needs at least one text or transliteration file`);
  if (s === 'collected' && texts.length && !texts.some((f) => f.coverage === 'complete')) E('status collected needs a file with coverage: complete (otherwise use partial)');
  if (s === 'testimonia' && ![...files, ...store].some((f) => f.content === 'testimonium')) E('status testimonia needs a testimonium file');
  if (s === 'scan-only' && !store.some((f) => ['scan', 'images'].includes(f.content))) E('status scan-only needs a scan or images entry under store:');
  if (s === 'link-only' && !links.length) E('status link-only needs links');
  if (entry && s === 'no-text' && !['lost', 'unpublished'].includes(entry.data.status)) W(`status no-text, but the catalog says ${entry.data.status}`);
  if (entry && ['lost', 'unpublished'].includes(entry.data.status) && ['collected'].includes(s)) W(`status collected, but the catalog says ${entry.data.status}`);

  if (changed && !errs.length) writeFileSync(srcPath, stringify(src, { lineWidth: 0 }));
  return { errs, warns, src };
}

function cmdCheck(argv) {
  const fill = argv.includes('--fill'), quiet = argv.includes('--quiet');
  const sel = argv.filter((a) => !a.startsWith('--'));
  const cat = catalogIndex();
  let folders = corpusFolders();
  if (sel.length) folders = folders.filter((f) => sel.some((s) => s === f.id || resolve(s) === f.dir || f.dir.startsWith(resolve(s) + '/')));
  let nErr = 0, nWarn = 0;
  for (const f of folders) {
    const { errs, warns } = checkFolder(f, cat, { fill });
    nErr += errs.length; nWarn += warns.length;
    if (!quiet) for (const w of warns) console.log(`warning  ${w}`);
    for (const e of errs) console.log(`ERROR    ${e}`);
  }
  if (!storeMounted()) console.log(`note: store ${STORE} is not mounted; store: entries were not checked`);
  console.log(`\n${folders.length} corpus folder(s): ${nErr} error(s), ${nWarn} warning(s)`);
  process.exit(nErr ? 1 : 0);
}

function cmdStats(argv) {
  const cat = catalogIndex();
  const byId = new Map(corpusFolders().map((f) => [f.id, f]));
  const statuses = [...CORPUS_ENUMS.status, 'pending'];
  const rows = {};
  let repoBytes = 0, nFiles = 0;
  for (const [id, c] of cat) {
    const region = c.data.region;
    rows[region] ||= Object.fromEntries(statuses.map((s) => [s, 0]));
    const f = byId.get(id);
    let s = 'pending';
    if (f && existsSync(join(f.dir, 'SOURCE.yaml'))) {
      try {
        const src = parse(readFileSync(join(f.dir, 'SOURCE.yaml'), 'utf8'));
        s = CORPUS_ENUMS.status.includes(src?.status) ? src.status : 'pending';
        for (const x of src?.files ?? []) { repoBytes += x.bytes ?? 0; nFiles++; }
      } catch { /* counted as pending */ }
    }
    rows[region][s]++;
  }
  if (argv.includes('--json')) { console.log(JSON.stringify(rows, null, 1)); return; }
  const md = argv.includes('--md');
  const head = ['region', ...statuses, 'total'];
  const lines = Object.entries(rows).map(([r, v]) => [r, ...statuses.map((s) => v[s]), statuses.reduce((a, s) => a + v[s], 0)]);
  const tot = ['all', ...statuses.map((s) => lines.reduce((a, l) => a + l[statuses.indexOf(s) + 1], 0)), cat.size];
  if (md) {
    console.log(`| ${head.join(' | ')} |\n|${head.map(() => '---').join('|')}|`);
    for (const l of [...lines, tot]) console.log(`| ${l.join(' | ')} |`);
  } else {
    for (const l of [head, ...lines, tot]) console.log(l.map((x, i) => String(x).padEnd(i ? 15 : 13)).join(''));
  }
  console.log(`\n${nFiles} files in the repo, ${(repoBytes / 1048576).toFixed(1)} MB`);
}

function cmdImportCuneiform([id, ...pnums]) {
  const cat = catalogIndex();
  const entry = cat.get(id);
  if (!entry) { console.error(`no catalog entry ${id}`); process.exit(1); }
  const { oracc, cdliRec } = loadIdx();
  const dir = join(CORPUS_DIR, entry.slice, id);
  mkdirSync(dir, { recursive: true });
  const srcPath = join(dir, 'SOURCE.yaml');
  const src = existsSync(srcPath) ? parse(readFileSync(srcPath, 'utf8')) : { id, status: 'partial', summary: 'TODO', files: [], links: [] };
  src.files ||= [];
  const today = new Date().toISOString().slice(0, 10);
  const lang = (entry.data.languages || []).join(', ') || 'unknown';
  const add = (f) => { src.files = src.files.filter((x) => x.path !== f.path); src.files.push(f); };
  const report = [];
  for (const p of pnums) {
    if (!/^P\d{6}$/.test(p)) { console.error(`not a P-number: ${p}`); process.exit(1); }
    let got = [];
    for (const o of oracc[p] || []) {
      const name = `${p}.oracc-${o.project.replace(/\//g, '-')}.txt`;
      copyFileSync(join(STORE, o.file), join(dir, name));
      add({ path: name, content: 'transliteration', language: lang, script: 'cuneiform, in Latin transliteration (ORACC conventions)',
        coverage: 'complete', coverage_note: 'As much of the tablet as ORACC transliterates; check the source for unpublished parts.',
        edition: `ORACC ${o.project} transliteration of ${p}`, source_url: o.page, license: o.license,
        license_class: 'cc0', license_url: 'https://creativecommons.org/publicdomain/zero/1.0/', retrieved: today,
        derived_from: o.source_json });
      got.push(`ORACC ${o.project}`);
    }
    const c = cdliRec(p);
    if (c?.status === 'ok') {
      const name = `${p}.cdli.atf`;
      copyFileSync(join(STORE, 'raw/cdli', `${p}.atf`), join(dir, name));
      add({ path: name, content: 'transliteration', language: lang, script: 'cuneiform, in C-ATF transliteration',
        coverage: 'complete', coverage_note: 'As much of the tablet as CDLI transliterates.',
        edition: `CDLI transliteration of ${p} (${c.designation ?? p}), inscription version ${c.inscription}`,
        source_url: c.atf_url, license: 'CDLI terms of use: transliterations may be freely copied and re-used with credit to CDLI (https://cdli.earth)',
        license_class: 'permissive-terms', license_url: 'https://cdli.earth/terms-of-use', retrieved: c.retrieved, derived_from: c.page });
      got.push('CDLI');
    }
    report.push(`${p}: ${got.length ? got.join(' + ') : `no open transliteration (CDLI: ${c?.status ?? 'not fetched: run node scripts/fetch-cdli.mjs ' + p})`}`);
  }
  writeFileSync(srcPath, stringify(src, { lineWidth: 0 }));
  console.log(report.join('\n'));
  console.log(`wrote ${relative(ROOT, srcPath)} (set status/summary/links, then: node scripts/corpus.mjs check ${id} --fill)`);
}

function loadIdx() {
  const cdli = JSON.parse(readFileSync(join(STORE, 'raw/cdli/index.json'), 'utf8'));
  const oracc = JSON.parse(readFileSync(join(STORE, 'raw/oracc/index.json'), 'utf8'));
  const cdliRec = (p) => { const r = join(STORE, 'raw/cdli', `${p}.record.json`); return existsSync(r) ? JSON.parse(readFileSync(r, 'utf8')) : cdli[p]; };
  return { oracc, cdliRec };
}

function cmdLookup([id]) {
  const entry = catalogIndex().get(id);
  if (!entry) { console.error(`no catalog entry ${id}`); process.exit(1); }
  const { oracc, cdliRec } = loadIdx();
  const own = new Set((entry.data.aliases || []).join(' ').match(/\bP\d{6}\b/g) || []);
  const all = [...new Set(JSON.stringify(entry.data).match(/\bP\d{6}\b/g) || [])];
  console.log(`${id} (${entry.data.kind}, ${entry.data.status}) slice ${entry.slice}`);
  if (!all.length) console.log('  no P-numbers in the catalog entry (try find-tablet with its museum numbers)');
  for (const p of all) {
    const c = cdliRec(p), o = oracc[p] || [];
    console.log(`  ${p} ${own.has(p) ? '[alias]   ' : '[mentioned]'} CDLI: ${c?.status ?? 'not fetched'}${c?.designation ? ` "${c.designation}"` : ''}` +
      `; ORACC: ${o.length ? o.map((x) => `${x.project} (${x.lines} lines)`).join(', ') : 'none'}`);
  }
}

function parseCsv(text) {
  const rows = []; let row = [], field = '', q = false;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (q) {
      if (ch === '"') { if (text[i + 1] === '"') { field += '"'; i++; } else q = false; }
      else field += ch;
    } else if (ch === '"') q = true;
    else if (ch === ',') { row.push(field); field = ''; }
    else if (ch === '\n') { row.push(field); rows.push(row); row = []; field = ''; }
    else if (ch !== '\r') field += ch;
  }
  if (field || row.length) { row.push(field); rows.push(row); }
  return rows;
}

function cmdFindTablet(queries) {
  const norm = (s) => s.toLowerCase().replace(/[\s._,;:()\[\]\/-]+/g, ' ').replace(/\b0+(\d)/g, '$1').trim();
  const qs = queries.map(norm);
  const hits = new Map();
  const csv = join(STORE, 'mirror/cdli-2022/cdli_cat.csv');
  const match = (text) => { const n = ' ' + norm(text) + ' '; return qs.some((q) => n.includes(' ' + q + ' ')); };
  if (existsSync(csv)) {
    const rows = parseCsv(readFileSync(csv, 'utf8'));
    const head = rows[0];
    const col = (name) => head.indexOf(name);
    const iId = col('id_text'), fields = ['designation', 'museum_no', 'accession_no', 'excavation_no',
      'primary_publication', 'publication_history'].map(col).filter((i) => i >= 0);
    for (const r of rows.slice(1)) {
      if (!fields.some((i) => r[i] && match(r[i]))) continue;
      const pid = 'P' + String(r[iId] ?? '').padStart(6, '0');
      hits.set(pid, `CDLI catalogue: ${r[col('designation')] ?? ''} | museum_no ${r[col('museum_no')] ?? ''} | ${r[col('period')] ?? ''} | ${r[col('genre')] ?? ''}`);
    }
  } else console.log('(CDLI catalogue not downloaded yet: mirror/cdli-2022/cdli_cat.csv)');
  const ox = join(STORE, 'mirror/oracc/_x');
  if (existsSync(ox)) {
    for (const proj of readdirSync(ox)) {
      const walk = (d) => { for (const f of readdirSync(d)) { const p = join(d, f); if (statSync(p).isDirectory()) { if (f !== 'corpusjson') walk(p); } else if (f === 'catalogue.json') scanCat(p, proj); } };
      walk(join(ox, proj));
    }
  }
  function scanCat(path, proj) {
    let cat; try { cat = JSON.parse(readFileSync(path, 'utf8')); } catch { return; }
    for (const [pid, m] of Object.entries(cat.members || {})) {
      if (match(Object.values(m).filter((v) => typeof v === 'string').join(' | '))) hits.set(pid + ` (${proj})`, `ORACC ${proj}: ${m.designation ?? ''} | ${m.museum_no ?? ''}`);
    }
  }
  if (!hits.size) console.log('no matches');
  for (const [k, v] of [...hits].slice(0, 60)) console.log(`${k}  ${v}`);
  if (hits.size > 60) console.log(`... ${hits.size - 60} more; make the query more specific`);
}

const [cmd, ...rest] = process.argv.slice(2);
if (cmd === 'check') cmdCheck(rest);
else if (cmd === 'stats') cmdStats(rest);
else if (cmd === 'import-cuneiform') cmdImportCuneiform(rest);
else if (cmd === 'lookup') cmdLookup(rest);
else if (cmd === 'find-tablet') cmdFindTablet(rest);
else { console.error('usage: node scripts/corpus.mjs check|stats|lookup|find-tablet|import-cuneiform ...'); process.exit(2); }

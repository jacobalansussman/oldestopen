#!/usr/bin/env node
// Automatic content checks on corpus/ that `corpus.mjs check` does not do (docs/CORPUS.md).
// No network, no agents: it opens every file and compares it with what SOURCE.yaml says about it.
//
//   node scripts/corpus-audit.mjs [--json <out.json>]
//
// Checks
//   script     under 20% of the letters in a text file are in the script its language implies (e.g. "Greek" but
//              almost all Latin letters: probably a translation or a transliteration labelled as text)
//   english    a Latin-letter file (Latin text, transliteration) in a non-English language reads like English prose
//   tiny       a text file under 200 bytes, or empty
//   encoding   not valid UTF-8
//   html       a .txt file with leftover HTML tags or entities
//   duplicate  the same file (sha256) stored under more than one entry
//   pd-year    license_class pd with an edition year of 1931 or later
//   pd-noyear  license_class pd with no edition_year (cannot be confirmed from the record)
//   broken     a store PDF or image that is cut off (no end marker) or not what its extension says
//   leftover   temporary or partial downloads in the store (.tmp, .part, .download, .crdownload, zero-byte)
//   licence    one host's files carry different licence classes (listed per host, for the licence pass)
import { readFileSync, existsSync, readdirSync, statSync, openSync, readSync, closeSync, writeFileSync } from 'node:fs';
import { join, relative, extname } from 'node:path';
import { createHash } from 'node:crypto';
import { parse } from 'yaml';
import { ROOT } from './lib.mjs';

const CORPUS = join(ROOT, 'corpus');
const STORE = process.env.OLDESTOPEN_STORE || '/Volumes/PaperLabResearch/oldestopen';
const flags = [];
const flag = (kind, where, detail) => flags.push({ kind, where, detail });

// Letter classes, counted over the text with markup removed.
const CLASSES = {
  greek: /[Ͱ-Ͽἀ-῿]/u,
  latin: /[A-Za-zÀ-ɏḀ-ỿ]/u,
  cjk: /[㐀-鿿豈-﫿\u{20000}-\u{2ffff}]/u,
  hebrew: /[֐-׿]/u,
  arabic: /[؀-ۿ]/u,
  devanagari: /[ऀ-ॿ]/u,
  syriac: /[܀-ݏ]/u,
  coptic: /[Ⲁ-⳿Ϣ-ϯ]/u,
  cuneiform: /[\u{12000}-\u{1254f}]/u,
  hieroglyph: /[\u{13000}-\u{1345f}]/u,
  linearb: /[\u{10000}-\u{100ff}]/u,
  tibetan: /[ༀ-࿿]/u,
};

// What the language and script fields lead us to expect. Returns the acceptable letter classes, or null if unknown.
function expected(f) {
  const s = `${f.language ?? ''} ${f.script ?? ''}`.toLowerCase();
  const translit = f.content === 'transliteration' || /translit|romani[sz]|latin (letters|script|alphabet)|iast|harvard-kyoto|velthuis|pinyin|atf|manuel de codage/.test(s);
  if (f.content === 'translation') return /english|french|german|italian|spanish|latin\b/.test(s) ? ['latin'] : null;
  if (translit) return ['latin'];
  if (/greek/.test(s)) return /coptic/.test(s) ? ['greek', 'coptic'] : ['greek'];
  if (/coptic/.test(s)) return ['coptic', 'greek'];
  if (/chinese|literary sinitic|wenyan/.test(s)) return ['cjk'];
  if (/hebrew|aramaic/.test(s)) return /syriac/.test(s) ? ['syriac'] : ['hebrew'];
  if (/syriac/.test(s)) return ['syriac'];
  if (/arabic|persian/.test(s)) return ['arabic'];
  if (/devanagari/.test(s)) return ['devanagari'];
  if (/sanskrit|prakrit|pali|pāli|ardhamagadhi|ardhamāgadhī/.test(s)) return ['devanagari', 'latin'];
  if (/tibetan/.test(s)) return ['tibetan'];
  if (/latin/.test(s)) return ['latin'];
  if (/akkadian|sumerian|egyptian|demotic|hieratic|linear [ab]|hittite|elamite|ugaritic|mycenaean/.test(s)) return ['latin', 'cuneiform', 'hieroglyph', 'linearb'];
  return null;
}

function bodyText(abs) {
  let t = readFileSync(abs, 'utf8');
  if (/\.(xml|tei|html?)$/i.test(abs)) {
    t = t.replace(/<teiHeader[\s\S]*?<\/teiHeader>/i, ' ').replace(/<note[\s\S]*?<\/note>/gi, ' ')
      .replace(/<[^>]+>/g, ' ').replace(/&[a-z#0-9]+;/gi, ' ');
  }
  // Provenance notes that collectors put at the top of a file, as '#' lines, are not the text.
  return t.split('\n').filter((l) => !/^\s*#/.test(l)).join('\n');
}

function letterShares(t) {
  const counts = Object.fromEntries(Object.keys(CLASSES).map((k) => [k, 0]));
  let total = 0;
  for (const ch of t) {
    for (const [k, re] of Object.entries(CLASSES)) if (re.test(ch)) { counts[k]++; total++; break; }
  }
  const shares = {};
  for (const k of Object.keys(counts)) shares[k] = total ? counts[k] / total : 0;
  return { shares, total };
}

const EN_STOP = new Set(['the', 'and', 'of', 'to', 'which', 'that', 'is', 'was', 'with', 'for', 'this', 'from', 'by', 'are', 'be', 'his', 'it', 'as', 'have', 'not']);
function englishRatio(t) {
  const words = t.toLowerCase().match(/[a-z]+/g) ?? [];
  if (words.length < 200) return 0;
  return words.filter((w) => EN_STOP.has(w)).length / words.length;
}

const isUtf8 = (buf) => { try { new TextDecoder('utf-8', { fatal: true }).decode(buf); return true; } catch { return false; } };
const sha = (abs) => createHash('sha256').update(readFileSync(abs)).digest('hex');
const host = (u) => { try { return new URL(u).hostname.replace(/^www\./, ''); } catch { return '(no url)'; } };

function tail(abs, n = 2048) {
  const size = statSync(abs).size, fd = openSync(abs, 'r'), len = Math.min(n, size), buf = Buffer.alloc(len);
  readSync(fd, buf, 0, len, size - len); closeSync(fd); return buf;
}
function head(abs, n = 16) {
  const fd = openSync(abs, 'r'), buf = Buffer.alloc(n); readSync(fd, buf, 0, n, 0); closeSync(fd); return buf;
}
function checkBinary(abs, where) {
  const ext = extname(abs).toLowerCase(), size = statSync(abs).size;
  if (size === 0) return flag('leftover', where, 'zero-byte file');
  if (ext === '.pdf') {
    if (!head(abs, 5).toString('latin1').startsWith('%PDF')) flag('broken', where, 'not a PDF (no %PDF header)');
    else if (!tail(abs).toString('latin1').includes('%%EOF')) flag('broken', where, 'PDF has no %%EOF: probably cut off');
  } else if (ext === '.jpg' || ext === '.jpeg') {
    const h = head(abs, 3), t = tail(abs, 2);
    if (!(h[0] === 0xff && h[1] === 0xd8)) flag('broken', where, 'not a JPEG');
    else if (!(t[0] === 0xff && t[1] === 0xd9)) flag('broken', where, 'JPEG has no end marker: probably cut off');
  } else if (ext === '.png') {
    if (head(abs, 8).toString('latin1') !== '\x89PNG\r\n\x1a\n') flag('broken', where, 'not a PNG');
    else if (!tail(abs, 12).toString('latin1').includes('IEND')) flag('broken', where, 'PNG has no IEND: probably cut off');
  }
}
function walk(dir, out = []) {
  if (!existsSync(dir)) return out;
  for (const f of readdirSync(dir)) {
    if (f === '.DS_Store') continue;
    const p = join(dir, f), st = statSync(p);
    if (st.isDirectory()) walk(p, out); else out.push(p);
  }
  return out;
}

const byHash = new Map(), hosts = new Map();
let nFolders = 0, nFiles = 0, nStore = 0, nChecked = 0;
const slices = existsSync(CORPUS) ? readdirSync(CORPUS).filter((s) => statSync(join(CORPUS, s)).isDirectory()) : [];
for (const slice of slices) {
  for (const id of readdirSync(join(CORPUS, slice))) {
    const dir = join(CORPUS, slice, id);
    if (!statSync(dir).isDirectory() || !existsSync(join(dir, 'SOURCE.yaml'))) continue;
    let src;
    try { src = parse(readFileSync(join(dir, 'SOURCE.yaml'), 'utf8')); } catch { continue; }
    nFolders++; if (src.checked === true) nChecked++;
    const recs = [...(src.files ?? []).map((f) => ({ ...f, _repo: true })), ...(src.store ?? []).map((f) => ({ ...f, _repo: false }))];
    for (const f of recs) {
      if (!f?.path) continue;
      const abs = f._repo ? join(dir, f.path) : join(STORE, f.path);
      const where = f._repo ? relative(ROOT, abs) : `store:${f.path}`;
      if (!existsSync(abs) || statSync(abs).isDirectory()) continue;
      f._repo ? nFiles++ : nStore++;
      // licence table, per host
      const h = host(f.source_url);
      if (!hosts.has(h)) hosts.set(h, { classes: new Map(), licences: new Map(), repoFiles: 0, storeFiles: 0, examples: [] });
      const H = hosts.get(h);
      H.classes.set(f.license_class, (H.classes.get(f.license_class) ?? 0) + 1);
      H.licences.set(String(f.license).slice(0, 120), (H.licences.get(String(f.license).slice(0, 120)) ?? 0) + 1);
      f._repo ? H.repoFiles++ : H.storeFiles++;
      if (H.examples.length < 3) H.examples.push(where);
      // public-domain claims
      if (f.license_class === 'pd') {
        const y = parseInt(f.edition_year, 10);
        if (y >= 1931) flag('pd-year', where, `pd, but edition_year ${f.edition_year}: needs a US non-renewal check or is not pd`);
        else if (!y && f._repo) flag('pd-noyear', where, `pd with no edition_year (${String(f.edition).slice(0, 80)})`);
      }
      if (f._repo) {
        const h2 = f.sha256 || sha(abs);
        if (!byHash.has(h2)) byHash.set(h2, []);
        byHash.get(h2).push(`${slice}/${id}/${f.path}`);
      }
      if (!['text', 'transliteration', 'testimonium', 'translation'].includes(f.content)) { if (!f._repo) checkBinary(abs, where); continue; }
      if (!/\.(txt|xml|atf|tei|md|csv|tsv|json|html?)$/i.test(abs)) { if (!f._repo) checkBinary(abs, where); continue; }
      const size = statSync(abs).size;
      if (size < 200) flag('tiny', where, `${size} bytes`);
      if (size > 40e6) continue;
      const buf = readFileSync(abs);
      if (!isUtf8(buf)) { flag('encoding', where, 'not valid UTF-8'); continue; }
      const raw = buf.toString('utf8');
      if (/\.txt$/i.test(abs)) {
        const tags = (raw.match(/<\/?(div|span|p|a|br|td|tr|table|li|ul|script|style|html|body)\b[^>]*>/gi) ?? []).length;
        const ents = (raw.match(/&(nbsp|amp|lt|gt|quot|#\d+);/g) ?? []).length;
        if (tags > 5 || ents > 20) flag('html', where, `${tags} HTML tags, ${ents} entities left in a .txt file`);
      }
      const want = expected(f);
      const body = bodyText(abs);
      const { shares, total } = letterShares(body);
      if (want && total >= 100) {
        const ok = want.reduce((a, k) => a + shares[k], 0);
        // Only a file with almost nothing in the expected script: an English note at the top of a short excerpt
        // can outweigh the text itself, so a middling share is not evidence of a wrong file.
        if (ok < 0.2) {
          const top = Object.entries(shares).sort((a, b) => b[1] - a[1]).slice(0, 2).map(([k, v]) => `${k} ${Math.round(v * 100)}%`).join(', ');
          flag('script', where, `${f.content} in "${f.language}" (${f.script ?? 'no script given'}), but letters are ${top}`);
        }
      }
      // For texts in Latin letters (Latin, transliterations) the script test cannot tell an English translation
      // from the original, so look at the words instead.
      if (f.content !== 'translation' && want?.[0] === 'latin' && !/english/i.test(f.language ?? '')) {
        const r = englishRatio(body);
        if (r > 0.10) flag('english', where, `${f.content} in "${f.language}", but ${Math.round(r * 100)}% of words are common English words`);
      }
    }
  }
}
for (const [h, paths] of byHash) {
  const entries = new Set(paths.map((p) => p.split('/').slice(0, 2).join('/')));
  if (entries.size > 1) flag('duplicate', paths[0], `same file in ${entries.size} entries: ${paths.join(', ')}`);
}
for (const area of ['scans', 'local-only', 'raw']) {
  for (const p of walk(join(STORE, area))) {
    const name = p.split('/').pop();
    if (/\.(tmp|part|download|crdownload)$/i.test(name) || name.startsWith('.~')) flag('leftover', `store:${relative(STORE, p)}`, 'temporary or partial download');
    else if (statSync(p).size === 0) flag('leftover', `store:${relative(STORE, p)}`, 'zero-byte file');
  }
}
for (const [h, H] of hosts) if (H.classes.size > 1) flag('licence', h, `classes ${[...H.classes].map(([k, v]) => `${k}×${v}`).join(', ')}`);

const kinds = {};
for (const f of flags) kinds[f.kind] = (kinds[f.kind] ?? 0) + 1;
console.log(`${nFolders} folders (${nChecked} checked), ${nFiles} repo files, ${nStore} store files`);
console.log(Object.entries(kinds).map(([k, v]) => `${k}: ${v}`).join('   ') || 'no flags');
const outIdx = process.argv.indexOf('--json');
if (outIdx > 0) {
  const hostTable = [...hosts].map(([h, H]) => ({ host: h, repo_files: H.repoFiles, store_files: H.storeFiles,
    classes: Object.fromEntries(H.classes), licences: Object.fromEntries(H.licences), examples: H.examples }))
    .sort((a, b) => b.repo_files + b.store_files - a.repo_files - a.store_files);
  writeFileSync(process.argv[outIdx + 1], JSON.stringify({ flags, hosts: hostTable }, null, 1));
  console.log(`wrote ${process.argv[outIdx + 1]}`);
} else {
  for (const f of flags.slice(0, 60)) console.log(`${f.kind.padEnd(9)} ${f.where}  ${f.detail}`);
  if (flags.length > 60) console.log(`... ${flags.length - 60} more (use --json)`);
}

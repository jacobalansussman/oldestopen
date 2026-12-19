#!/usr/bin/env node
// Turn ORACC open-data project zips (mirror/oracc/<project>.zip, CC0) into plain transliterations.
//
//   node scripts/oracc-extract.mjs [--store DIR]
//
// For every text in every zip, writes <store>/raw/oracc/<project>/<P|Q|X-number>.txt: one line per tablet line,
// "label. word word ...", with "@surface"/"@column" headers and "$ ..." state lines, as ORACC displays it.
// Writes <store>/raw/oracc/index.json: text id -> [{project, file, lines, sha256, license, source_json}].
import { readdirSync, mkdirSync, writeFileSync, readFileSync, existsSync, statSync, renameSync } from 'node:fs';
import { join, basename } from 'node:path';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';

const args = process.argv.slice(2);
const i = args.indexOf('--store');
const STORE = i >= 0 ? args[i + 1] : process.env.OLDESTOPEN_STORE || '/Volumes/PaperLabResearch/oldestopen';
const ZIPS = join(STORE, 'mirror', 'oracc');
const X = join(ZIPS, '_x');
const OUT = join(STORE, 'raw', 'oracc');
mkdirSync(OUT, { recursive: true });
const sha = (s) => createHash('sha256').update(s).digest('hex');

function render(doc) {
  const out = [];
  let line = null, nlines = 0;
  const flush = () => { if (line) out.push(line.trimEnd()); line = null; };
  const walk = (n) => {
    if (!n || typeof n !== 'object') return;
    if (n.node === 'd') {
      if (n.type === 'line-start') { flush(); nlines++; line = `${n.label ?? n.n}. `; }
      else if (n.type === 'surface' || n.type === 'column' || n.type === 'object') { flush(); out.push(`@${n.subtype ?? n.type}${n.label ? ' ' + n.label : ''}`); }
      else if (n.type === 'nonx') { flush(); out.push(`$ ${n.strict ? (n.extent ?? '') + ' ' + (n.scope ?? '') + ' ' + (n.state ?? '') : n.text ?? ''}`.replace(/\s+/g, ' ').trim()); }
      else if (n.type === 'cell-end' && line) line += '| ';
      else if (n.type === 'field-start' && line) line += '; ';
    } else if (n.node === 'l') {
      if (line == null) line = '';
      line += (n.frag ?? n.f?.form ?? '') + ' ';
    }
    for (const c of n.cdl || []) walk(c);
  };
  walk(doc);
  flush();
  return { lines: nlines, text: out.map((l) => l.replace(/\|\s*$/, '').replace(/\s+\|/g, ' |')).join('\n') + '\n' };
}

const index = {};
for (const z of readdirSync(ZIPS).filter((f) => f.endsWith('.zip')).sort()) {
  const project = basename(z, '.zip');
  const dir = join(X, project);
  if (!existsSync(dir) || statSync(join(ZIPS, z)).mtimeMs > statSync(dir).mtimeMs) {
    mkdirSync(dir, { recursive: true });
    execFileSync('unzip', ['-q', '-o', join(ZIPS, z), '-d', dir]);
  }
  // zips unpack to <project path>/corpusjson/*.json (path may be nested, e.g. cams/gkab)
  const found = execFileSync('find', [dir, '-path', '*/corpusjson/*.json'], { encoding: 'utf8' }).split('\n').filter(Boolean);
  let n = 0, bad = 0;
  for (const f of found) {
    let doc;
    try { doc = JSON.parse(readFileSync(f, 'utf8')); } catch { bad++; continue; }
    const id = doc.textid || basename(f, '.json');
    const { text, lines } = render(doc);
    if (!lines) continue;
    mkdirSync(join(OUT, project), { recursive: true });
    const file = join(OUT, project, `${id}.txt`);
    const body = `# ORACC ${doc.project}, ${id}. Source: ${doc.source}/${id} (${doc.license}; ${doc['license-url']}). Extracted ${doc['UTC-timestamp'] ?? ''}.\n` + text;
    // rewrite only when changed: agents may be copying these files while a re-extraction runs
    if (!existsSync(file) || readFileSync(file, 'utf8') !== body) { writeFileSync(file + '.tmp', body); renameSync(file + '.tmp', file); }
    (index[id] ||= []).push({ project: doc.project, file: join('raw', 'oracc', project, `${id}.txt`), lines,
      sha256: sha(text), license: doc.license, page: `https://oracc.museum.upenn.edu/${doc.project}/${id}`,
      source_json: f.slice(STORE.length + 1) });
    n++;
  }
  console.log(`${project}: ${n} texts${bad ? `, ${bad} unreadable JSON files skipped` : ''}`);
}
writeFileSync(join(OUT, 'index.json.tmp'), JSON.stringify(index, null, 1));
renameSync(join(OUT, 'index.json.tmp'), join(OUT, 'index.json')); // atomic: agents may be reading it
console.log(`${Object.keys(index).length} distinct text ids`);

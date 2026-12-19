#!/usr/bin/env node
// Scope report for the catalog: counts by region, status, kind; borderline, lost, unpublished.
//   node scripts/stats.mjs [--md]   (--md prints Markdown tables)
import { validateAll, byDate, fmtRange, ENUMS, SCOPE_LIMIT } from './lib.mjs';

const md = process.argv.includes('--md');
const { catalog, problems, errors } = validateAll();
if (errors.length) console.log(`(note: ${errors.length} validation error(s); run npm run validate)\n`);

const count = (xs, f) => xs.reduce((m, x) => (m[f(x)] = (m[f(x)] || 0) + 1, m), {});
const table = (title, rows, cols) => {
  if (md) {
    console.log(`\n### ${title}\n\n| ${cols.join(' | ')} |\n|${cols.map(() => '---').join('|')}|`);
    for (const r of rows) console.log(`| ${r.join(' | ')} |`);
  } else {
    console.log(`\n${title}`);
    console.log('  ' + cols.map((c, i) => String(c).padEnd(i === 0 ? 22 : 10)).join(''));
    for (const r of rows) console.log('  ' + r.map((c, i) => String(c).padEnd(i === 0 ? 22 : 10)).join(''));
  }
};

const regions = ENUMS.region.filter((r) => catalog.some((c) => c.region === r));
table('Texts by region and status', regions.map((r) => {
  const xs = catalog.filter((c) => c.region === r);
  const s = count(xs, (c) => c.status);
  const items = xs.reduce((n, c) => n + (Number.isInteger(c.contents?.approx_items) ? c.contents.approx_items : 0), 0);
  return [r, xs.length, s.published || 0, s['partially-published'] || 0, s.unpublished || 0, s.lost || 0, items];
}), ['region', 'texts', 'published', 'partial', 'unpublished', 'lost', '~items']);

const k = count(catalog, (c) => c.kind);
table('Texts by kind', Object.entries(k).sort((a, b) => b[1] - a[1]), ['kind', 'texts']);

const claims = count(catalog, (c) => c.contents?.contains_claims ?? 'unset');
table('Contains problems/claims?', Object.entries(claims), ['contains_claims', 'texts']);

const border = catalog.filter((c) => c.borderline).sort(byDate);
console.log(`\nBorderline (date range runs past ${SCOPE_LIMIT} CE): ${border.length}`);
for (const c of border) console.log(`  ${fmtRange(c.composition).padEnd(22)} ${c.title}`);

const totalItems = catalog.reduce((n, c) => n + (Number.isInteger(c.contents?.approx_items) ? c.contents.approx_items : 0), 0);
console.log(`\nTotal: ${catalog.length} texts, ~${totalItems} items (problems/propositions/table lines, rough), ` +
  `${problems.length} problem entries (${problems.filter((p) => p.status === 'open').length} open).`);

#!/usr/bin/env node
// Lean audit (docs/RULES.md §5): every entry's lean.statement must exist and be a Prop; every resolved entry's
// lean.resolution must prove the statement (status true) or its negation (status false); #print axioms of each may
// list only propext, Classical.choice, Quot.sound.
//
//   node scripts/audit-lean.mjs            generate lean/.audit/Audit.lean, run it on a Colab worker
//                                          (colab/fleet.sh lean), check the output
//   node scripts/audit-lean.mjs --gen      only write lean/.audit/Audit.lean
//   node scripts/audit-lean.mjs --local    run with the local `lake env lean` instead (needs lean/.lake: not on the Mac)
//   node scripts/audit-lean.mjs --worker 3 use Colab worker 3
import { mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { validateAll, ROOT } from './lib.mjs';

const ALLOWED = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const args = process.argv.slice(2);
const { problems, errors } = validateAll();
if (errors.length) { console.error(`fix validation errors first (npm run validate): ${errors.length}`); process.exit(1); }

const NAME = /^[A-Za-z_][A-Za-z0-9_'.]*$/;
const lines = ['import OldestOpen', 'import OldestOpen1277', ''];
const expect = [];   // { id, decl, role }
for (const p of problems) {
  const { statement, resolution } = p.lean ?? {};
  if (!statement) continue;
  for (const d of [statement, resolution].filter(Boolean))
    if (!NAME.test(d)) { console.error(`${p._file}: "${d}" is not a plain Lean name`); process.exit(1); }
  lines.push(`-- ${p.id} (${p.status})`, `#check (${statement} : Prop)`, `#print axioms ${statement}`);
  expect.push({ id: p.id, decl: statement, role: 'statement' });
  if ((p.status === 'true' || p.status === 'false') && resolution) {
    lines.push(`example : ${p.status === 'false' ? '¬ ' : ''}${statement} := ${resolution}`, `#print axioms ${resolution}`);
    expect.push({ id: p.id, decl: resolution, role: `resolution (${p.status})` });
  }
  lines.push('');
}
const dir = join(ROOT, 'lean', '.audit');
mkdirSync(dir, { recursive: true });
writeFileSync(join(dir, 'Audit.lean'), lines.join('\n'));
console.log(`wrote lean/.audit/Audit.lean (${expect.length} declarations from ${problems.length} entries)`);
if (args.includes('--gen')) process.exit(0);

const worker = args.includes('--worker') ? args[args.indexOf('--worker') + 1] : undefined;
const run = args.includes('--local')
  ? spawnSync('lake', ['env', 'lean', '.audit/Audit.lean'], { cwd: join(ROOT, 'lean'), encoding: 'utf8', maxBuffer: 1 << 30,
    env: { ...process.env, PATH: `${process.env.HOME}/.elan/bin:${process.env.PATH}` } })
  : spawnSync(join(ROOT, 'colab', 'fleet.sh'), ['lean', '.audit/Audit.lean', ...(worker ? [worker] : [])], { encoding: 'utf8', maxBuffer: 1 << 30 });
const out = `${run.stdout ?? ''}\n${run.stderr ?? ''}`;
const flat = out.replace(/\s+/g, ' ');

const failures = [];
if (run.status !== 0) failures.push(`Lean exited with status ${run.status}`);
for (const m of out.matchAll(/^.*:\d+:\d+: error.*$/gm)) failures.push(m[0].trim());
for (const e of expect) {
  const esc = e.decl.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const dep = flat.match(new RegExp(`'${esc}' depends on axioms: \\[([^\\]]*)\\]`));
  const none = flat.match(new RegExp(`'${esc}' does not depend on any axioms`));
  if (!dep && !none) { failures.push(`${e.id}: no #print axioms output for ${e.decl} (${e.role})`); continue; }
  const axioms = dep ? dep[1].split(',').map((s) => s.trim()).filter(Boolean) : [];
  const bad = axioms.filter((a) => !ALLOWED.has(a));
  if (bad.length) failures.push(`${e.id}: ${e.decl} (${e.role}) uses disallowed axioms: ${bad.join(', ')}`);
  else console.log(`ok   ${e.id}: ${e.decl} (${e.role}) axioms [${axioms.join(', ')}]`);
}
if (failures.length) {
  console.log('\nAUDIT FAILED');
  for (const f of failures) console.log(`  ${f}`);
  console.log(`\n--- Lean output ---\n${out.trim()}`);
  process.exit(1);
}
console.log('\nAUDIT PASSED');

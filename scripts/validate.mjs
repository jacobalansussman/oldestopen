#!/usr/bin/env node
// Validate catalog/ and problems/ against docs/SCHEMA.md.
//   node scripts/validate.mjs                 everything
//   node scripts/validate.mjs catalog/egypt   only report files under these paths (references are still checked
//                                             against the whole catalog)
//   --quiet                                   hide warnings
import { relative, resolve } from 'node:path';
import { validateAll, ROOT } from './lib.mjs';

const args = process.argv.slice(2);
const quiet = args.includes('--quiet');
const filters = args.filter((a) => !a.startsWith('--')).map((a) => relative(ROOT, resolve(a)));
const keep = (line) => filters.length === 0 || filters.some((f) => line.startsWith(f));

const { catalog, problems, errors, warnings } = validateAll();
const errs = errors.filter(keep), warns = warnings.filter(keep);
if (!quiet) for (const w of warns) console.log(`warning  ${w}`);
for (const e of errs) console.log(`ERROR    ${e}`);
console.log(`\n${catalog.length} catalog entries, ${problems.length} problem entries: ` +
  `${errs.length} error(s), ${warns.length} warning(s)${filters.length ? ` under ${filters.join(', ')}` : ''}`);
process.exit(errs.length ? 1 : 0);

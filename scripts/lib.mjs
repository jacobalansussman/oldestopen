// Shared loading and validation for catalog/ and problems/ (see docs/SCHEMA.md).
import { readFileSync, readdirSync } from 'node:fs';
import { join, relative, basename } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parse } from 'yaml';

export const ROOT = fileURLToPath(new URL('..', import.meta.url));
export const CATALOG_DIR = join(ROOT, 'catalog');
export const PROBLEMS_DIR = join(ROOT, 'problems');
export const SCHOOLS_FILE = join(ROOT, 'schools.yaml');

// Earliest plausible composition date (CE) for a text to be in scope: Nicomachus of Gerasa, c. 100 CE (RULES §7).
export const SCOPE_LIMIT = 120;
export const SECOND_SURVEY_LIMIT = 1277;
export const THIRD_SURVEY_LIMIT = 1600;
export const NICOMACHUS = 100;

export const ENUMS = {
  region: ['egypt', 'mesopotamia', 'greek', 'roman', 'chinese', 'indian', 'islamic', 'europe', 'byzantine', 'other'],
  kind: ['treatise', 'problem-text', 'procedure-text', 'table', 'school-exercise', 'group', 'fragment',
    'testimonium', 'passage', 'inscription', 'object'],
  status: ['published', 'partially-published', 'unpublished', 'lost'],
  transmission: ['original-artifact', 'manuscript-tradition', 'indirect', 'translation-only', 'none'],
  contains_claims: ['yes', 'no', 'unclear'],
  public_domain: ['yes', 'no', 'likely', 'unknown'],
  confidence: ['high', 'medium', 'low'],
  problemKind: ['yes-no', 'classification', 'find', 'construction'],
  problemStatus: ['open', 'true', 'false', 'independent'],
  fidelity: ['unchecked', 'passed', 'failed'],
  reading: ['as-written', 'restored', 'edited'],
  attribution: ['unchecked', 'word-for-word', 'plain-meaning', 'contested'],
  errorKind: ['copying', 'computation', 'conceptual', 'notation', 'unknown'],
  errorOrigin: ['composition', 'transmission', 'edition', 'unknown'],
};

const CATALOG_KEYS = ['id', 'title', 'aliases', 'region', 'culture', 'languages', 'scripts', 'author', 'scribe',
  'kind', 'status', 'transmission', 'composition', 'earliest_witness', 'provenance', 'location', 'contents',
  'editions', 'digital', 'unpublished_note', 'lost_note', 'history', 'references', 'confidence', 'borderline'];
const PROBLEM_KEYS = ['id', 'title', 'statement', 'caveat', 'kind', 'date', 'source', 'status', 'proof', 'lean',
  'error', 'other_formalizations', 'notes'];
const PROOF_KEYS = ['citation', 'year', 'note'];
const SOURCE_KEYS = ['text', 'author', 'work', 'locus', 'citation', 'witness', 'scribe', 'original', 'translation',
  'emendation', 'attribution', 'attribution_note'];
// Attribution grades that count for the ranking: the headline and "Next in line" (RULES §2). Contested entries count
// but are marked. "Next in line" also shows the next open entry at each stricter grade (GRADE_TIERS).
export const HEADLINE_GRADES = ['word-for-word', 'plain-meaning', 'contested'];
export const GRADE_TIERS = [
  { label: 'Including contested readings', grades: ['word-for-word', 'plain-meaning', 'contested'] },
  { label: 'Plain meaning', grades: ['word-for-word', 'plain-meaning'] },
  { label: 'Word for word', grades: ['word-for-word'] },
];
const LEAN_KEYS = ['statement', 'resolution', 'fidelity', 'reading'];
const ERROR_KEYS = ['suspected', 'kind', 'origin', 'propagated', 'expected', 'note'];
const SLUG = /^[a-z0-9]+(-[a-z0-9]+)*$/;

export function walkYaml(dir) {
  let entries;
  try { entries = readdirSync(dir, { withFileTypes: true }); } catch { return []; }
  const out = [];
  for (const e of entries) {
    const p = join(dir, e.name);
    if (e.isDirectory()) out.push(...walkYaml(p));
    else if (e.isFile() && /\.ya?ml$/.test(e.name)) out.push(p);
  }
  return out.sort();
}

function load(file) {
  const rel = relative(ROOT, file);
  try {
    // yaml 1.2 core schema: "yes"/"no" stay strings, which the enums above expect.
    return { file, rel, data: parse(readFileSync(file, 'utf8'), { prettyErrors: true }) };
  } catch (e) {
    return { file, rel, data: null, parseError: String(e.message || e).split('\n')[0] };
  }
}

export function loadAll() {
  return {
    catalog: walkYaml(CATALOG_DIR).map(load),
    problems: walkYaml(PROBLEMS_DIR).map(load),
  };
}

const isInt = (v) => Number.isInteger(v);
const isStr = (v) => typeof v === 'string' && v.trim().length > 0;

function checkRange(r, label, errs, { required }) {
  if (r == null) { if (required) errs.push(`${label} is required`); return; }
  if (typeof r !== 'object') { errs.push(`${label} must be a mapping`); return; }
  if (!isInt(r.earliest) || !isInt(r.latest)) { errs.push(`${label}.earliest and .latest must be integers (negative = BCE)`); return; }
  if (r.earliest === 0 || r.latest === 0) errs.push(`${label}: there is no year 0`);
  if (r.earliest > r.latest) errs.push(`${label}: earliest (${r.earliest}) is after latest (${r.latest})`);
}

function checkEnum(v, name, label, errs, { required = false } = {}) {
  if (v == null) { if (required) errs.push(`${label} is required`); return; }
  if (!ENUMS[name].includes(v)) errs.push(`${label} must be one of ${ENUMS[name].join(' | ')} (got ${JSON.stringify(v)})`);
}

function unknownKeys(obj, allowed, errs) {
  for (const k of Object.keys(obj)) if (!allowed.includes(k)) errs.push(`unknown key "${k}" (typo? see docs/SCHEMA.md)`);
}

export function validateCatalogEntry(d, rel) {
  const errs = [], warns = [];
  if (d == null || typeof d !== 'object' || Array.isArray(d)) return { errs: ['file is not a YAML mapping'], warns };
  unknownKeys(d, CATALOG_KEYS, warns);
  if (!isStr(d.id) || !SLUG.test(d.id)) errs.push('id must be a lowercase slug');
  else if (basename(rel).replace(/\.ya?ml$/, '') !== d.id) errs.push(`id "${d.id}" must equal the file name`);
  if (!isStr(d.title)) errs.push('title is required');
  checkEnum(d.region, 'region', 'region', errs, { required: true });
  checkEnum(d.kind, 'kind', 'kind', errs, { required: true });
  checkEnum(d.status, 'status', 'status', errs, { required: true });
  checkEnum(d.transmission, 'transmission', 'transmission', errs);
  checkEnum(d.confidence, 'confidence', 'confidence', errs, { required: true });
  checkRange(d.composition, 'composition', errs, { required: true });
  if (d.earliest_witness != null) {
    if (typeof d.earliest_witness !== 'object') errs.push('earliest_witness must be a mapping');
    else if (d.earliest_witness.earliest != null || d.earliest_witness.latest != null)
      checkRange(d.earliest_witness, 'earliest_witness', errs, { required: false });
  }
  if (isInt(d.composition?.earliest) && d.composition.earliest > THIRD_SURVEY_LIMIT)
    errs.push(`out of scope: composition.earliest ${d.composition.earliest} is after ${THIRD_SURVEY_LIMIT} CE (RULES §7)`);
  if (!d.contents || !isStr(d.contents.summary)) errs.push('contents.summary is required');
  else {
    checkEnum(d.contents.contains_claims, 'contains_claims', 'contents.contains_claims', errs);
    if (d.contents.approx_items != null && !isInt(d.contents.approx_items)) errs.push('contents.approx_items must be an integer');
  }
  if (!Array.isArray(d.references) || d.references.filter(isStr).length === 0) errs.push('references: at least one URL or citation is required');
  for (const [i, ed] of (Array.isArray(d.editions) ? d.editions : []).entries()) {
    if (!ed || !isStr(ed.citation)) errs.push(`editions[${i}].citation is required`);
    checkEnum(ed?.public_domain, 'public_domain', `editions[${i}].public_domain`, errs);
  }
  if (d.editions != null && !Array.isArray(d.editions)) errs.push('editions must be a list');
  if (d.digital != null && !Array.isArray(d.digital)) errs.push('digital must be a list');
  if (d.aliases != null && !Array.isArray(d.aliases)) errs.push('aliases must be a list');
  if (d.status === 'lost' && !isStr(d.lost_note)) warns.push('status lost: add lost_note (how we know it existed)');
  if ((d.status === 'unpublished' || d.status === 'partially-published') && !isStr(d.unpublished_note))
    warns.push(`status ${d.status}: add unpublished_note`);
  if (!isStr(d.history)) warns.push('history (historical and cultural context) is empty');
  return { errs, warns };
}

export function validateProblem(d, rel, catalogIds) {
  const errs = [], warns = [];
  if (d == null || typeof d !== 'object' || Array.isArray(d)) return { errs: ['file is not a YAML mapping'], warns };
  unknownKeys(d, PROBLEM_KEYS, warns);
  // YAML reads an unquoted `status: true` / `status: false` as a boolean; accept it as the word.
  if (typeof d.status === 'boolean') d.status = String(d.status);
  if (!isStr(d.id) || !SLUG.test(d.id)) errs.push('id must be a lowercase slug');
  else if (basename(rel).replace(/\.ya?ml$/, '') !== d.id) errs.push(`id "${d.id}" must equal the file name`);
  if (!isStr(d.title)) errs.push('title is required');
  if (!isStr(d.statement)) errs.push('statement is required');
  checkEnum(d.kind, 'problemKind', 'kind', errs, { required: true });
  checkEnum(d.status, 'problemStatus', 'status', errs, { required: true });
  checkRange(d.date, 'date', errs, { required: true });
  if (!d.source || typeof d.source !== 'object') errs.push('source is required');
  else {
    checkEnum(d.source.attribution, 'attribution', 'source.attribution', errs, { required: true });
    if (d.source.attribution && d.source.attribution !== 'unchecked'
      && (!isStr(d.source.original) || !isStr(d.source.translation)))
      errs.push(`source.attribution ${d.source.attribution} requires the quote: source.original and source.translation (RULES §2)`);
    if (d.source.attribution === 'contested' && !isStr(d.source.attribution_note))
      errs.push('source.attribution contested requires source.attribution_note with the other reading');
    if (d.source.text != null && !catalogIds.has(d.source.text)) errs.push(`source.text "${d.source.text}" is not a catalog id`);
    if (d.source.text == null && !isStr(d.source.citation)) errs.push('source.citation is required when source.text is null');
    for (const k of Object.keys(d.source)) if (!SOURCE_KEYS.includes(k)) warns.push(`unknown key source.${k}`);
  }
  if (!d.lean || typeof d.lean !== 'object') errs.push('lean is required');
  else {
    checkEnum(d.lean.fidelity, 'fidelity', 'lean.fidelity', errs, { required: true });
    // A Lean resolution means "checked in Lean" (RULES §1, §5); settling itself needs only a published proof.
    if (d.lean.resolution != null) {
      if (!isStr(d.lean.resolution)) errs.push('lean.resolution must be a Lean declaration name or null');
      if (!isStr(d.lean.statement)) errs.push('lean.resolution requires lean.statement');
      if (d.status === 'open') errs.push('an open entry cannot have lean.resolution');
      if (d.status === 'independent') errs.push('Lean checks of independence are not supported yet (RULES §5: fails closed)');
    }
    checkEnum(d.lean.reading, 'reading', 'lean.reading', errs, { required: true });
    if (d.source?.emendation != null && d.lean.reading !== 'as-written')
      errs.push('source.emendation is set: formalize the unemended reading (lean.reading: as-written), RULES §2');
    for (const k of Object.keys(d.lean)) if (!LEAN_KEYS.includes(k)) warns.push(`unknown key lean.${k}`);
  }
  // The published proof that settles an entry (RULES §1, §4).
  if (d.status && d.status !== 'open') {
    if (!d.proof || typeof d.proof !== 'object' || !isStr(d.proof.citation))
      errs.push(`status ${d.status} requires proof.citation (the published proof that settles it)`);
  } else if (d.proof != null) errs.push('an open entry cannot have a proof block');
  if (d.proof && typeof d.proof === 'object') {
    for (const k of Object.keys(d.proof)) if (!PROOF_KEYS.includes(k)) warns.push(`unknown key proof.${k}`);
    if (d.proof.year != null && !isInt(d.proof.year)) errs.push('proof.year must be an integer or null');
  }
  // Errors in the source (RULES §2): required on false entries, a marked suspicion on open ones, absent on true ones.
  const e = d.error;
  if (e != null) {
    if (typeof e !== 'object' || Array.isArray(e)) errs.push('error must be a mapping');
    else {
      for (const k of Object.keys(e)) if (!ERROR_KEYS.includes(k)) warns.push(`unknown key error.${k}`);
      checkEnum(e.kind, 'errorKind', 'error.kind', errs, { required: true });
      checkEnum(e.origin, 'errorOrigin', 'error.origin', errs, { required: true });
      if (e.propagated != null && typeof e.propagated !== 'boolean') errs.push('error.propagated must be true, false or null');
      if (e.suspected != null && typeof e.suspected !== 'boolean') errs.push('error.suspected must be true or false');
      if (d.status === 'true') errs.push('a true entry cannot have an error block');
      if (d.status === 'false' && e.suspected) errs.push('error.suspected must be false once the entry is disproved (status false)');
      if (d.status === 'open' && !e.suspected) errs.push('an open entry may carry an error block only with suspected: true');
    }
  } else if (d.status === 'false') errs.push('status false requires an error block (kind and origin may be unknown)');
  return { errs, warns };
}

export function matchSchool(c, rule) {
  if (!rule || typeof rule !== 'object') return false;
  const slice = c._file.split('/')[1];
  const bySlice = Array.isArray(rule.slices) && rule.slices.includes(slice);
  const byRegion = Array.isArray(rule.regions) && rule.regions.includes(c.region);
  const excluded = Array.isArray(rule.exclude_regions) && rule.exclude_regions.includes(c.region);
  return (bySlice || byRegion) && !excluded;
}

export function loadSchools() {
  return load(SCHOOLS_FILE);
}

// Validate everything. Returns { catalog, problems, schools, errors, warnings } with each entry's data normalized.
export function validateAll() {
  const { catalog, problems } = loadAll();
  const schoolsDoc = loadSchools();
  const errors = [], warnings = [];
  const push = (list, rel, msgs) => msgs.forEach((m) => list.push(`${rel}: ${m}`));
  const ids = new Map();
  const aliases = new Map();
  for (const c of catalog) {
    if (c.parseError) { errors.push(`${c.rel}: YAML parse error: ${c.parseError}`); continue; }
    const { errs, warns } = validateCatalogEntry(c.data, c.rel);
    push(errors, c.rel, errs); push(warnings, c.rel, warns);
    const id = c.data?.id;
    if (id) {
      if (ids.has(id)) errors.push(`${c.rel}: duplicate id "${id}" (also ${ids.get(id)})`);
      else ids.set(id, c.rel);
    }
    for (const a of [c.data?.title, ...(Array.isArray(c.data?.aliases) ? c.data.aliases : [])]) {
      if (!isStr(a)) continue;
      const key = a.toLowerCase().replace(/[^a-z0-9]/g, '');
      if (key.length < 4) continue;
      if (aliases.has(key) && aliases.get(key) !== c.rel) warnings.push(`${c.rel}: name/alias "${a}" also used by ${aliases.get(key)} (duplicate text?)`);
      else aliases.set(key, c.rel);
    }
    if (c.data?.composition && isInt(c.data.composition.earliest) && isInt(c.data.composition.latest))
      c.data.borderline = c.data.composition.earliest <= SCOPE_LIMIT && c.data.composition.latest > SCOPE_LIMIT;
  }
  const catalogIds = new Set(ids.keys());
  const pids = new Map();
  for (const p of problems) {
    if (p.parseError) { errors.push(`${p.rel}: YAML parse error: ${p.parseError}`); continue; }
    const { errs, warns } = validateProblem(p.data, p.rel, catalogIds);
    push(errors, p.rel, errs); push(warnings, p.rel, warns);
    const id = p.data?.id;
    if (id) {
      if (pids.has(id)) errors.push(`${p.rel}: duplicate id "${id}" (also ${pids.get(id)})`);
      else pids.set(id, p.rel);
    }
  }
  const catalogList = catalog.filter((c) => c.data).map((c) => ({ ...c.data, _file: c.rel }));
  const problemIds = new Set(pids.keys());
  const schools = schoolsDoc.data ?? { eras: [], schools: [] };
  if (schoolsDoc.parseError) errors.push(`${schoolsDoc.rel}: YAML parse error: ${schoolsDoc.parseError}`);
  else if (schoolsDoc.data) {
    const sids = new Set();
    const ancientRules = [];
    for (const s of schools.schools ?? []) {
      if (!isStr(s.id) || !SLUG.test(s.id)) errors.push(`schools.yaml: invalid school id ${JSON.stringify(s.id)}`);
      else if (sids.has(s.id)) errors.push(`schools.yaml: duplicate school id "${s.id}"`);
      else sids.add(s.id);
      for (const fid of s.featured_ids ?? []) {
        if (!catalogIds.has(fid)) errors.push(`schools.yaml (${s.id}): unknown featured_id "${fid}"`);
      }
      for (const pid of s.problem_ids ?? []) {
        if (!problemIds.has(pid)) errors.push(`schools.yaml (${s.id}): unknown problem_id "${pid}"`);
      }
      if (s.match) ancientRules.push(s);
    }
    if (ancientRules.length) {
      for (const c of catalogList) {
        if (c._file.startsWith('catalog/survey-120-1277/') || c._file.startsWith('catalog/survey-1278-1600/')) continue;
        const hits = ancientRules.filter((s) => matchSchool(c, s.match));
        if (hits.length === 0) warnings.push(`schools.yaml: catalog entry ${c.id} (${c._file}) matches no ancient school`);
        else if (hits.length > 1) errors.push(`schools.yaml: catalog entry ${c.id} matches multiple schools (${hits.map((h) => h.id).join(', ')})`);
      }
    }
  }
  return {
    catalog: catalogList,
    problems: problems.filter((p) => p.data).map((p) => ({ ...p.data, _file: p.rel })),
    schools,
    errors, warnings,
  };
}

// RULES §3: order by latest, then earliest, then id.
export function byDate(a, b) {
  const da = a.date ?? a.composition, db = b.date ?? b.composition;
  return da.latest - db.latest || da.earliest - db.earliest || String(a.id).localeCompare(String(b.id));
}

export function fmtYear(y) { return y < 0 ? `${-y} BCE` : `${y} CE`; }
export function fmtRange(r) {
  if (!r || !isInt(r.earliest) || !isInt(r.latest)) return 'date unknown';
  const { earliest: a, latest: b } = r;
  if (a === b) return `c. ${fmtYear(a)}`;
  if (a < 0 && b < 0) return `${-a}–${-b} BCE`;
  if (a > 0 && b > 0) return `${a}–${b} CE`;
  return `${-a} BCE – ${b} CE`;
}

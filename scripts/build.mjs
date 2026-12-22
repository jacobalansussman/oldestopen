#!/usr/bin/env node
// Build the static site into _site/ from catalog/ and problems/ (nothing on the site is hand-written).
//   node scripts/build.mjs      then open _site/index.html (or: npm run serve)
import { mkdirSync, writeFileSync, copyFileSync } from 'node:fs';
import { join } from 'node:path';
import { validateAll, byDate, fmtRange, matchSchool, ROOT, SCOPE_LIMIT, SECOND_SURVEY_LIMIT, THIRD_SURVEY_LIMIT, HEADLINE_GRADES, GRADE_TIERS } from './lib.mjs';

const { catalog, problems, schools: schoolsData, errors } = validateAll();
if (errors.length) {
  console.error(errors.map((e) => `ERROR ${e}`).join('\n'));
  console.error(`\nbuild stopped: ${errors.length} validation error(s)`);
  process.exit(1);
}
const OUT = join(ROOT, '_site');
mkdirSync(OUT, { recursive: true });

const esc = (s) => String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
// Turns a bare github.com/owner/repo address in already-escaped text into a link.
const linkRepos = (html) => html.replace(/\bgithub\.com\/[\w.-]+\/[\w.-]*\w/g, (m) => `<a href="https://${m}">${m}</a>`);
const REPO = 'https://github.com/jacobalansussman/oldestopen';
const textById = new Map(catalog.map((c) => [c.id, c]));
const byText = new Map();
for (const p of problems) {
  const t = p.source?.text;
  if (!t || !textById.has(t)) continue;
  if (!byText.has(t)) byText.set(t, []);
  byText.get(t).push(p);
}
const STATUS = {
  open: 'Open',
  true: 'Proved',
  false: 'Disproved',
  independent: 'Independent',
};
const fmtNum = (n) => Number(n).toLocaleString('en-US');

// Entries settled after they went on the home page stay there, crossed out. The box above each one gives the lead
// sentence below, then the entry's own proof.note (status and limits) and proof.citation.
const RETIRED_PROVED = {
  'ibn-al-khawwam-cube-and-square': {
    label: 'Settled, December 2026',
    note: 'A procedure now decides, for any given positive rational number, whether it can be divided this way, and the procedure has been proved correct. The proof rests on the rank part of the Birch and Swinnerton-Dyer conjecture, for which OpenAI released a proof formalized in Lean on December 19, 2026.',
  },
  'ibn-al-khawwam-two-cubes': {
    label: 'Settled, December 2026',
    note: 'A procedure now decides, for any given positive rational number, whether it can be divided this way, and the procedure has been proved correct. The proof rests on the rank part of the Birch and Swinnerton-Dyer conjecture, for which OpenAI released a proof formalized in Lean on December 19, 2026.',
  },
  'pacioli-congruent-number-decision': {
    label: 'Settled, December 2026',
    note: 'A procedure now decides, for any given positive rational number, whether it is a congruent number, and the procedure has been proved correct. The proof rests on the rank part of the Birch and Swinnerton-Dyer conjecture, for which OpenAI released a proof formalized in Lean on December 19, 2026.',
  },
};
const isCrossedOut = (p) => Object.prototype.hasOwnProperty.call(RETIRED_PROVED, p.id);
const open = problems.filter((p) => p.status === 'open').sort(byDate);
const activeOpen = open.filter((p) => !isCrossedOut(p));
const settled = problems.filter((p) => p.status !== 'open').sort(byDate);
// The oldest entries in a list sorted by date, with any ties.
const oldest = (list) => list.length ? list.filter((p) => p.date.latest === list[0].date.latest && p.date.earliest === list[0].date.earliest) : [];
// The headline: the oldest open entries whose attribution counts (RULES §2: word for word, plain meaning, or contested).
const eligible = activeOpen.filter((p) => HEADLINE_GRADES.includes(p.source?.attribution));
const head = oldest(eligible);
const rest = [...open.filter((p) => !head.includes(p)), ...problems.filter((p) => isCrossedOut(p) && p.status !== 'open')].sort(byDate);
// Next in line: the next open entries at each grade (GRADE_TIERS). Tiers that pick the same entries share one group.
const nextGroups = [];
for (const t of GRADE_TIERS) {
  const picks = oldest(rest.filter((p) => !isCrossedOut(p) && t.grades.includes(p.source?.attribution)));
  if (!picks.length) continue;
  const same = nextGroups.find((g) => g.picks.length === picks.length && g.picks.every((p) => picks.includes(p)));
  if (same) same.labels.push(t.label); else nextGroups.push({ labels: [t.label], picks });
}
// The other open entries are listed oldest first; an entry that is next in line at some grade carries that label.
const lowerFirst = (l) => l.charAt(0).toLowerCase() + l.slice(1);
const nextLabel = (p) => {
  const g = nextGroups.find((x) => x.picks.includes(p));
  return g ? `<p class="tier">Next in line: ${g.labels.map((l) => esc(lowerFirst(l))).join(' <span aria-hidden="true">·</span> ')}</p>\n  ` : '';
};
// The second (120–1277 CE) and third (1278–1600 CE) surveys are completed across obtainable digital sources.
// The five amicable-number entries make four statements that depend on one another (docs/attribution-audits.md,
// "How the four amicable statements depend on each other"). The note is shown only while all five are listed.
const AMICABLE_IDS = ['thabit-infinitely-many-amicable', 'ibn-sina-amicable-rule', 'al-baghdadi-amicable-rule',
  'ibn-fallus-amicable-rule', 'ibn-fallus-amicable-without-end'];
const amicableNote = AMICABLE_IDS.every((id) => rest.some((p) => p.id === id)) ? `
  <p class="provisional">The five amicable-number entries below amount to four distinct statements, and they are linked.
  If the rule given by Ibn Sīnā, al-Baghdādī, and Ibn Fallūs produced pairs without end, Thābit's rule would too, and
  there would be infinitely many amicable pairs; the reverse is not known to hold. Three of the four also turn on one
  question: whether 3·2ⁿ⁻¹&nbsp;−&nbsp;1 and 3·2ⁿ&nbsp;−&nbsp;1 are ever both prime for any n above 7. If they never
  are, Thābit's rule produces only the three known pairs, and the later rule always holds, because only n&nbsp;=&nbsp;2
  and n&nbsp;=&nbsp;4 would ever meet its conditions and both give amicable pairs. Whether infinitely many amicable pairs
  exist would still be open. Nothing is proved either way. These links are our own observation, not taken from the
  literature; the details are in <a href="${REPO}/blob/main/docs/attribution-audits.md">the attribution audits</a>.</p>` : '';
// Entries after the survey's cut-off are backups from outside the survey (RULES §7).
const outside = (p) => p.date.earliest > SCOPE_LIMIT;
// A note in the list, just above the first entry later than the completed third survey (now Goldbach, 1742).
const firstPastSurvey = rest.find((p) => p.date.earliest > THIRD_SURVEY_LIMIT);
const surveyGapNote = (p) => p === firstPastSurvey ? `<p class="provisional survey-gap"><strong>Not yet searched
  comprehensively past this point.</strong> Our completed digital surveys so far reach ${THIRD_SURVEY_LIMIT}&nbsp;CE
  (covering c.&nbsp;3350&nbsp;BCE–120&nbsp;CE, 120–${SECOND_SURVEY_LIMIT}&nbsp;CE, and 1278–${THIRD_SURVEY_LIMIT}&nbsp;CE).
  Later centuries have only been searched briefly, so open problems older than the ${rest.filter((q) => q.date.earliest > THIRD_SURVEY_LIMIT).length === 1 ? 'entry' : 'entries'} below may
  still be missing from this list.</p>
  ` : '';
// Entries older than the headline, and how many of them are checked in Lean (RULES §1).
const olderEntries = head.length ? problems.filter((p) => byDate(p, head[0]) < 0 && !head.includes(p)) : [];
const olderChecked = olderEntries.filter((p) => p.status !== 'open' && p.lean?.resolution).length;
const olderOpen = olderEntries.filter((p) => p.status === 'open').length;
const olderTextsListed = new Set(olderEntries.map((p) => p.source?.text).filter(Boolean)).size;

// A single display year for a date range: the midpoint, rounded to a precision that fits the range's width.
function circa(r) {
  const span = r.latest - r.earliest;
  const step = span === 0 ? 1 : span <= 20 ? 1 : span <= 100 ? 10 : 50;
  let y = Math.round((r.earliest + r.latest) / 2 / step) * step;
  if (y === 0) y = 1;
  return { approx: span > 0, num: Math.abs(y), era: y < 0 ? 'BCE' : 'CE' };
}
const yearText = (r) => { const c = circa(r); return `${c.approx ? 'c. ' : ''}${c.num} ${c.era}`; };
const era = (y) => (y < 0 ? 'BCE' : 'CE');
const yr = (y) => `${Math.abs(y)}\u00a0${era(y)}`; // keep a year and its era on one line
const rangeProse = (r) => r.earliest === r.latest ? `in ${yr(r.earliest)}`
  : era(r.earliest) === era(r.latest) ? `between ${Math.abs(r.earliest)} and ${yr(r.latest)}`
  : `between ${yr(r.earliest)} and ${yr(r.latest)}`;

function sourceLine(p) {
  const s = p.source ?? {};
  const t = s.text ? textById.get(s.text) : null;
  const rawWho = s.author ?? t?.author;
  const work = s.work ?? t?.title;
  const who = rawWho && work && work.toLowerCase().startsWith(rawWho.toLowerCase()) ? null : rawWho;
  return [who, work && `<cite>${esc(work)}</cite>`, s.locus].filter(Boolean).map((x) => (x.startsWith?.('<cite>') ? x : esc(x))).join(', ');
}

// How directly the source says it (RULES §2).
const GRADE = {
  'word-for-word': 'Word for word',
  'plain-meaning': 'Plain meaning',
  contested: 'Contested reading',
};
const GREEK = /[\u0370-\u03ff\u1f00-\u1fff]/;
const ARABIC = /[\u0600-\u06ff]/;

function quote(p) {
  const s = p.source ?? {};
  if (!s.original && !s.translation) return '';
  const lang = s.original && GREEK.test(s.original) ? ' lang="grc"' : s.original && ARABIC.test(s.original) ? ' lang="ar" dir="rtl"' : '';
  return `<figure class="quote">
    ${s.original ? `<blockquote class="original"${lang}>${esc(s.original.trim())}</blockquote>` : ''}
    ${s.translation ? `<blockquote class="translation">${esc(s.translation.trim())}</blockquote>` : ''}
    <figcaption>${GRADE[s.attribution] ? `<span class="grade">${esc(GRADE[s.attribution])}</span> · ` : ''}${esc(s.citation ?? '')}</figcaption>
  </figure>
  ${s.attribution_note ? `<details class="why"><summary>Why this grade?</summary><p>${esc(s.attribution_note.trim())}</p></details>` : ''}`;
}

function cleanProof(p) {
  if (p.status === 'open' || !p.proof?.citation) return '';
  let text = p.proof.citation.trim();
  if (p.lean?.resolution) {
    text = text.replace(/\s*Checked in Lean\s*\([^)]*\)\.?\s*$/i, '').trim();
  }
  return text ? `<span>${esc(text)}${Number.isInteger(p.proof.year) ? ` (${p.proof.year})` : ''}</span>` : '';
}

function card(p, big = false, showDate = !big) {
  const unchecked = !p.source?.attribution || p.source.attribution === 'unchecked';
  // Open entries show their Lean statement; settled ones show the proof that settles them and whether Lean has checked it.
  const retired = RETIRED_PROVED[p.id];
  const shown = retired ? 'open' : p.status;
  const lean = shown === 'open'
    ? (p.lean?.statement ? `<span>Lean statement: <code>${esc(p.lean.statement)}</code></span>` : '<span class="muted">no Lean statement yet</span>')
    : (p.lean?.resolution ? `<span>Verified in Lean: <code>${esc(p.lean.resolution)}</code></span>` : '<span class="muted">not yet checked in Lean</span>');
  const proof = retired ? '' : cleanProof(p);
  const c = circa(p.date);
  const dateHeader = showDate ? `<p class="item-year">${c.approx ? '<span class="circa">c.</span>' : ''}<span class="num">${c.num}</span><span class="era">${c.era}</span>${p.date.earliest !== p.date.latest ? `<span class="range">${esc(fmtRange(p.date))}</span>` : ''}</p>` : '';
  // Small print under the year, e.g. how a Hijri date converts (date.note).
  const dateNote = showDate && p.date.note ? `<p class="date-note">${esc(p.date.note.trim())}</p>` : '';
  const retiredBox = retired
    ? `<div class="retired-note"><p><span class="badge true">${esc(retired.label)}</span> ${esc(retired.note)}</p><p>${p.proof?.note ? `${esc(p.proof.note.trim())} ` : ''}The entry as it stood is kept below, crossed out.</p>${p.proof?.citation ? `<p class="retired-source">${linkRepos(esc(p.proof.citation.trim()))}</p>` : ''}</div>`
    : '';
  return `<article class="${big ? 'hero-item' : 'item'}${retired ? ' crossed-out' : ''}">
  ${dateHeader}
  ${dateNote}
  ${retiredBox}
  <div class="${retired ? 'struck-body' : 'card-body'}">
  <${big ? 'h2' : 'h3'}>${esc(p.title)}</${big ? 'h2' : 'h3'}>
  <p class="statement">${esc(p.statement.trim())}</p>
  ${p.caveat ? `<p class="caveat">${esc(p.caveat.trim())}</p>` : ''}
  ${quote(p)}
  <p class="meta"><span>${sourceLine(p)}</span>${outside(p) ? `<span class="muted">outside the survey (after ${SCOPE_LIMIT}&nbsp;CE)</span>` : ''}</p>
  <p class="meta"><span class="badge ${esc(shown)}">${esc(STATUS[shown])}</span>${proof}${lean}
  ${unchecked ? '<span class="muted">attribution not yet verified against the original text</span>' : ''}</p>
  </div>
</article>`;
}

// Problems that are sometimes called ancient open problems (RULES §2; docs/attribution-audits.md).
const NOT_HERE = `<details class="why not-here">
  <summary>Why isn't Brahmagupta's "three squares" problem listed—and why is the congruent number problem dated to 1494 instead of the 10th century?</summary>
  <p>Both are often cited as much older open problems, but in neither case do the earlier texts actually pose the
  general open question.</p>
  <p><strong>Brahmagupta's three squares problem (628&nbsp;CE).</strong> A 2026 paper describes finding all pairs
  of numbers <i>x</i> and <i>y</i> such that <i>x</i>&nbsp;+&nbsp;<i>y</i>, <i>x</i>&nbsp;−&nbsp;<i>y</i>, and
  <i>xy</i>&nbsp;+&nbsp;1 are all perfect squares as an open problem going back to Brahmagupta. In fact, Brahmagupta
  only asked for a single pair as an astronomy puzzle (<cite>Brāhmasphuṭasiddhānta</cite> 18.83) and supplied a rule
  that generates solutions (18.72), solving his own problem. Asking for <em>every</em> such pair is a new question
  dating to 2026.</p>
  <p><strong>Why the congruent number problem is dated to 1494, not the 10th century.</strong> The congruent number
  decision problem—now listed above (crossed out, dated 1494)—is often traced to two 10th-century Arabic texts
  (preserved in Paris, BnF arabe 2457), but both simply generate congruent numbers as <em>outputs</em> from right
  triangles; neither takes an arbitrary number as <em>input</em> and asks whether it qualifies. Later authors tackled
  narrower pieces: Fibonacci (1225) solved the case of 5 and correctly noted that many numbers fail, while Ibn
  al-Khawwām (1277) asked only about 10 (which fails). The earliest verified statement of the general decision
  question appears in Luca Pacioli's <cite>Summa de arithmetica</cite> (1494, fols.&nbsp;14v and 15v), shown crossed
  out above between Ibn al-Khawwām (1277) and Goldbach (1742) because it was settled in December 2026 conditional on
  the rank part of the Birch and Swinnerton-Dyer conjecture. The first systematic answers came in the 1850s (Genocchi
  and Collins).</p>
  <p class="date-note">Full textual evidence and quotations are set out in
  <a href="${REPO}/blob/main/docs/attribution-audits.md">the attribution audits</a>. Fibonacci's
  <cite>Liber quadratorum</cite> has not yet been re-read in full for an earlier wording of the general question.</p>
</details>`;

const WHY_SO_FEW = `<details class="why not-here">
  <summary>Why are there so few ancient open problems?</summary>
  <p>Four filters narrow the ancient record dramatically:</p>
  <ul>
    <li><strong>Genre:</strong> Most surviving pre-modern mathematical texts—across Mesopotamia, Egypt, China, India,
    Greece, and the Islamic world—are worked manuals, tables, or treatises that pair problems with solutions.
    Explicitly listing unsolved problems (as Ibn al-Khawwām did) was uncommon, and offhand conjectures were rarely
    preserved until printed correspondence and journals began recording informal, unproven remarks alongside finished
    work.</li>
    <li><strong>Most were solved:</strong> Almost every concrete ancient problem in geometry, astronomy, and algebra
    has been settled over the centuries—from circle-squaring and angle-trisection to cubics, Pell's equation, and
    sphere volumes. The few survivors are accidental landmines in pure number theory (primes, divisors, rational
    points on curves), where a one-sentence claim can require modern machinery.</li>
    <li><strong>Construction vs. classification:</strong> Pre-modern authors usually gave methods to generate
    solutions or worked specific examples, rather than asking to classify <em>all</em> numbers with a property.</li>
    <li><strong>Survival:</strong> We have Fermat's margin notes and thousands of Euler's private letters; from
    antiquity, almost all that survives are polished final treatises.</li>
  </ul>
</details>`;

// Public address (docs: README "Deploying"); used for canonical links and link previews.
const SITE = 'https://oldestopenmathproblem.com';
const DESCRIPTION = 'The oldest documented unsolved mathematical problem or claim, verified against primary sources and tracked in Lean.';

// Light/dark toggle. With no saved choice the browser's prefers-color-scheme decides (light when it reports none).
// Choosing the theme the browser already prefers clears the saved choice, so the page follows the browser again.
const ICONS = '<svg class="moon" viewBox="0 0 24 24" aria-hidden="true"><path d="M20.5 14.2A8.5 8.5 0 0 1 9.8 3.5a8.5 8.5 0 1 0 10.7 10.7z"/></svg>'
  + '<svg class="sun" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4.2"/><path d="M12 2v2.5M12 19.5V22M2 12h2.5M19.5 12H22M4.9 4.9l1.8 1.8M17.3 17.3l1.8 1.8M4.9 19.1l1.8-1.8M17.3 6.7l1.8-1.8"/></svg>';
const THEME_SCRIPT = `(function(){var b=document.querySelector('.theme-toggle');if(!b)return;
var mq=window.matchMedia('(prefers-color-scheme: dark)'),root=document.documentElement;
function cur(){return root.dataset.theme||(mq.matches?'dark':'light')}
function label(){b.setAttribute('aria-label',cur()==='dark'?'Switch to light mode':'Switch to dark mode')}
b.addEventListener('click',function(){var next=cur()==='dark'?'light':'dark';
if(next===(mq.matches?'dark':'light')){delete root.dataset.theme;try{localStorage.removeItem('theme')}catch(e){}}
else{root.dataset.theme=next;try{localStorage.setItem('theme',next)}catch(e){}}label()});
if(mq.addEventListener)mq.addEventListener('change',label);else if(mq.addListener)mq.addListener(label);label()})();
(function(){var d=document.querySelector('#rules details');if(!d)return;
function open(){if(location.hash==='#rules')d.open=true}
open();window.addEventListener('hashchange',open);
document.querySelectorAll('a[href$="#rules"]').forEach(function(a){a.addEventListener('click',function(){d.open=true})})})();
(function(){var b=document.querySelector('.toggle-all');if(!b)return;
var gs=[].slice.call(document.querySelectorAll('.era-group'));
function sync(){var any=gs.some(function(d){return !d.open});b.textContent=any?'Expand all':'Collapse all';b.dataset.action=any?'open':'close'}
b.addEventListener('click',function(){var open=b.dataset.action==='open';gs.forEach(function(d){d.open=open});sync()});
gs.forEach(function(d){d.addEventListener('toggle',sync)});sync()})();
(function(){var tabs=[].slice.call(document.querySelectorAll('.era-tab'));if(!tabs.length)return;
var panels=[].slice.call(document.querySelectorAll('.era-panel'));
function show(era,pushHash){tabs.forEach(function(t){t.setAttribute('aria-selected',t.dataset.era===era?'true':'false')});
panels.forEach(function(p){p.hidden=p.id!=='panel-'+era});
if(pushHash){try{history.replaceState(null,'','#'+era)}catch(e){}}}
tabs.forEach(function(t){t.addEventListener('click',function(){show(t.dataset.era,true)})});
function fromHash(){var h=location.hash.slice(1);if(h==='ancient'||h==='middle'||h==='modern'){show(h,false);return}
var el=h&&document.getElementById(h);if(el){var p=el.closest('.era-panel');if(p)show(p.id.replace('panel-',''),false)}}
fromHash();window.addEventListener('hashchange',fromHash);
var btns=[].slice.call(document.querySelectorAll('.filter-btn'));
var cards=[].slice.call(document.querySelectorAll('#panel-ancient .school-card'));
btns.forEach(function(btn){btn.addEventListener('click',function(){var f=btn.dataset.filter;
btns.forEach(function(x){x.setAttribute('aria-pressed',x===btn?'true':'false')});
cards.forEach(function(c){c.classList.toggle('hidden',f!=='all'&&c.dataset.tags.split(',').indexOf(f)===-1)})})})})();`;

const page = (title, body, active, path = '') => `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title>
<meta name="description" content="${esc(DESCRIPTION)}">
${path == null ? '' : `<link rel="canonical" href="${SITE}/${path}">`}
<meta property="og:type" content="website">
<meta property="og:title" content="${esc(title)}">
<meta property="og:description" content="${esc(DESCRIPTION)}">
${path == null ? '' : `<meta property="og:url" content="${SITE}/${path}">`}
<meta name="twitter:card" content="summary">
<link rel="icon" href="favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="style.css">
<script>try{var t=localStorage.getItem('theme');if(t==='light'||t==='dark')document.documentElement.dataset.theme=t}catch(e){}</script>
</head>
<body>
<header class="site">
  <a class="brand" href="index.html">Oldest Open<span class="brand-long"> Math Problem</span></a>
  <nav><a href="index.html"${active === 'home' ? ' aria-current="page"' : ''}>Problems</a><a href="entries.html"${active === 'entries' ? ' aria-current="page"' : ''}>Entries</a><a href="schools.html"${active === 'schools' ? ' aria-current="page"' : ''}>Schools</a><a href="catalog.html"${active === 'catalog' ? ' aria-current="page"' : ''}>Sources</a><a href="index.html#rules">Rules</a><button class="theme-toggle" type="button" aria-label="Switch between light and dark mode" title="Toggle light/dark mode">${ICONS}</button></nav>
</header>
<main>
${body}
</main>
<footer class="site">
  <p>${fmtNum(catalog.length)} source text${catalog.length === 1 ? '' : 's'} cataloged · ${fmtNum(problems.length)} ${problems.length === 1 ? 'entry' : 'entries'} (${fmtNum(open.length)} open, ${fmtNum(settled.length)} settled) · built ${new Date().toISOString().slice(0, 10)}</p>
  <p><a href="${REPO}">Data, Lean proofs, and code on GitHub</a></p>
</footer>
<script>${THEME_SCRIPT}</script>
</body>
</html>
`;

const heroSource = head.length && head.every((p) => p.source?.text && p.source.text === head[0].source?.text);
const hc = head.length ? circa(head[0].date) : null;
const older = head.length ? catalog.filter((c) => c.composition.latest < head[0].date.latest).length : 0;
const home = `
<section class="hero">
  ${head.length ? `<p class="lede">The oldest open problem${head.length > 1 ? 's' : ''} in mathematics date${head.length > 1 ? '' : 's'} to</p>
  <p class="year">${hc.approx ? '<span class="circa">c.</span>' : ''}<span class="num">${hc.num}</span><span class="era">${hc.era}</span></p>
  <p class="year-note">${heroSource ? `${sourceLine({ source: { ...head[0].source, locus: null } })}, written ` : 'Written '}${esc(rangeProse(head[0].date))}.</p>`
  : '<p class="lede">No open problems have been cataloged yet.</p>'}
</section>

<section class="headline">
  ${head.map((p) => card(p, true)).join('\n')}
  <p class="provisional"><strong>Provisional:</strong> Of ${fmtNum(older)} cataloged texts older than the headline,
  ${fmtNum(olderTextsListed)} have yielded ${fmtNum(olderEntries.length)} ${olderEntries.length === 1 ? 'entry' : 'entries'}
  (the remaining texts are lost, unpublished, inaccessible, or make no mathematical claim).${olderEntries.length
    ? ` ${olderOpen ? `${fmtNum(olderOpen)} of those older entries ${olderOpen === 1 ? 'is' : 'are'} open` : 'None are open'},
  and ${fmtNum(olderChecked)} ${olderChecked === 1 ? 'has' : 'have'} been verified in Lean; most readings still come
  from a single pass through the text and have not yet been independently audited.` : ''} If any older problem turns
  out to be unsolved, it will take the headline.</p>
</section>

<section class="definition" id="rules">
  <details>
    <summary>What "open" means here</summary>
    <p>This site tracks the oldest documented mathematical problem or claim that remains <strong>unsolved</strong>—neither
    proved true, disproved, nor shown to be independent. A published proof settles an entry.</p>
    <p><strong>Lean is how we verify our work.</strong> Each open problem is formalized in Lean&nbsp;4 with Mathlib
    (a system for machine-checked proofs) to pin down its exact mathematical statement. Older settled problems and
    claims are also formalized in Lean over time, so that the record of everything older is verified by machine rather
    than taken on trust.</p>
    <p><strong>Independent</strong> means shown to be neither provable nor disprovable from ZFC (the standard axioms
    of set theory), assuming ZFC is consistent. Problems about a specific axiom system, such as whether Euclid's
    parallel postulate follows from his other postulates, are judged against that system instead.</p>
    <p>Both questions and claims count—including false claims, which are settled by proving their negation. "Which
    <i>n</i>?" problems are settled by a list proved to be complete or an algorithm proved to be correct. Entries are
    dated to when their source text was written.</p>
    <p><strong>The author must actually have said it.</strong> Every entry quotes its source in the original language,
    verified against a reliable edition rather than a modern summary. Each entry is graded on how directly the passage
    supports it: <strong>word for word</strong> (stated explicitly), <strong>plain meaning</strong> (the natural
    reading of the author's words), or <strong>contested</strong> (the words are present, but careful readers disagree
    on what they mean). All three count toward the record, with contested entries clearly marked; the list of other
    open problems below flags the next entry in line at each grade. Later restatements do not count: if a later writer asks for more than the
    original author did—asking for all solutions where the author asked for one, for example—that is a new problem,
    dated to whoever first posed it.</p>
    <p>Entries are titled and stated in their authors' own terms. If a later theorem shows an entry is equivalent to a
    famous modern problem, that connection is noted without changing the entry's date.</p>
    <p>The record can change: a newly excavated tablet, a manuscript read for the first time, or a redated text can
    push the headline further back. If a cache of Old Babylonian cuneiform tablets turned up tomorrow asking whether
    P&nbsp;=&nbsp;NP, the headline would jump back nearly four thousand years—once the tablets were published, dated,
    verified to ask that exact question, and formalized in Lean.</p>
  </details>
</section>

<section>
  <h2>Other old open problems</h2>
  ${rest.length ? `<p class="provisional">Every other open entry on record, ordered from oldest to newest${rest.some(isCrossedOut) ? `, together with ${rest.filter(isCrossedOut).length === 3 ? 'three entries' : `${fmtNum(rest.filter(isCrossedOut).length)} entries`} settled in December 2026, which are kept crossed out` : ''}. For each one,
  we separate three questions. <strong>Is the mathematics open?</strong> The status badge gives the verdict, and the
  note below the statement explains which reading it applies to. <strong>Did the author actually say it?</strong> The
  attribution grade below the quotation measures how directly the text supports the claim, and "Why this grade?" sets
  out the competing reading. <strong>Is it independent?</strong> The same note records whether the entry builds on an
  earlier one. Any entry labeled "Next in line" would take the headline at that strictness tier if the problems above it
  were settled.</p>${rest.some(outside) ? `
  <p class="provisional">All of these fall after our first systematic survey (through ${SCOPE_LIMIT}&nbsp;CE). Our
  second (${SCOPE_LIMIT}–${SECOND_SURVEY_LIMIT}&nbsp;CE) and third (1278–${THIRD_SURVEY_LIMIT}&nbsp;CE) surveys are now
  completed across the digital sources we could obtain and search—yielding no additional still-open problems between
  1278 and ${THIRD_SURVEY_LIMIT}&nbsp;CE beyond Luca Pacioli's 1494 congruent-number decision question (shown crossed
  out below, settled conditional on the December 2026 weak BSD proof). Many print-only, manuscript-only, or
  copyrighted works could not be checked, and centuries after ${THIRD_SURVEY_LIMIT}&nbsp;CE have only been searched
  briefly, so earlier open problems from unchecked editions, manuscripts, or post-${THIRD_SURVEY_LIMIT} sources may
  still emerge.</p>` : ''}${amicableNote}` : ''}
  ${rest.length ? rest.map((p) => `${surveyGapNote(p)}${nextLabel(p)}${card(p)}`).join('\n')
    : '<p class="muted">No other entries yet. Problems and claims from the older source texts have yet to be extracted.</p>'}
  ${NOT_HERE}
  ${WHY_SO_FEW}
</section>

<section>
  <h2>Settled</h2>
  ${settled.length ? `<p>${fmtNum(settled.length)} entries across ${fmtNum(new Set(settled.map((p) => p.source?.text).filter(Boolean)).size)} source texts
  are settled (${fmtNum(settled.filter((p) => p.status === 'true').length)} true and
  ${fmtNum(settled.filter((p) => p.status === 'false').length)} false), with ${fmtNum(settled.filter((p) => p.lean?.resolution).length)} verified in Lean.</p>
  <p><a href="entries.html">Browse all entries by text →</a></p>` : '<p class="muted">None yet.</p>'}
</section>
`;

const TRADITION = {
  egypt: 'Egyptian',
  mesopotamia: 'Mesopotamian',
  greek: 'Greek',
  roman: 'Roman',
  chinese: 'Chinese',
  indian: 'Indian',
  islamic: 'Islamic',
  europe: 'European',
  byzantine: 'Byzantine',
  other: 'Other',
};
const KIND = {
  treatise: 'Treatise',
  'problem-text': 'Problem text',
  'procedure-text': 'Procedure text',
  table: 'Table',
  'school-exercise': 'School exercise',
  group: 'Group',
  fragment: 'Fragment',
  testimonium: 'Testimonium',
  passage: 'Passage',
  inscription: 'Inscription',
  object: 'Object',
};
const LANG_DISPLAY = {
  'none (uninscribed objects)': 'None (uninscribed)',
  unknown: 'Unknown',
  'unknown (possibly Mixe-Zoquean)': 'Unknown (possibly Mixe-Zoquean)',
  'unknown (probably Mayan)': 'Unknown (probably Mayan)',
  'Sumerian logograms (a terse, partly artificial Sumerian), with one to three Akkadian words': 'Sumerian logograms (with Akkadian)',
  'Sumerian logograms (a terse, partly artificial Sumerian rendering Akkadian expressions)': 'Sumerian logograms',
  'Sumerian logograms (with the single Akkadian word ina)': 'Sumerian logograms (with Akkadian)',
  'Sumerian logograms (with the single Akkadian word u, "and")': 'Sumerian logograms (with Akkadian)',
  'Sumerian logograms (by analogy with YBC 4698)': 'Sumerian logograms',
  'Sumerograms (logographic writing; by analogy with the surviving series tablets, whose underlying language is debated)': 'Sumerian logograms',
  'Akkadian (Old Babylonian), with Sumerian logograms (by analogy with YBC 4662 and YBC 4663)': 'Akkadian (Old Babylonian), with Sumerian logograms',
  'Akkadian (Old Babylonian) and/or Sumerian logograms (not checked)': 'Akkadian (Old Babylonian) / Sumerian logograms',
  'Old Church Slavonic (translation; the original language is debated)': 'Old Church Slavonic (translation)',
};
const fmtLang = (l) => LANG_DISPLAY[l] ?? l;
function fmtUnit(u) {
  if (!u) return '';
  return u
    .replace(/\s*\([^)]*\)/g, '')
    .replace(/;.*$/, '')
    .replace(/,\s*(besides|preserved|each|one of|plus|followed by|of which|as counted|numbered).*$/i, '')
    .replace(/\s+(as counted by|tagged in|described by|in CHIC|of Konow|in sections|in Books|on 9 papyri|in the four|reported by|with era years|with numerical|with mathematical|with procedures|of mathematical commentary).*$/i, '')
    .trim()
    .replace(/,\s*$/, '');
}

const TIERS = [
  ['Published', (c) => c.status === 'published' || c.status === 'partially-published'],
  ['Known but unpublished', (c) => c.status === 'unpublished'],
  ['Known but lost', (c) => c.status === 'lost'],
];
const ERAS = [
  ['Before 3500 BCE', (y) => y < -3500],
  ['3500–2000 BCE', (y) => y >= -3500 && y < -2000],
  ['2000–1500 BCE', (y) => y >= -2000 && y < -1500],
  ['1500–1000 BCE', (y) => y >= -1500 && y < -1000],
  ['1000–500 BCE', (y) => y >= -1000 && y < -500],
  ['500–300 BCE', (y) => y >= -500 && y < -300],
  ['300–100 BCE', (y) => y >= -300 && y < -100],
  ['100–1 BCE', (y) => y >= -100 && y < 0],
  [`1–${SCOPE_LIMIT} CE`, (y) => y >= 1 && y <= SCOPE_LIMIT],
  ['121–500 CE (Late Antiquity)', (y) => y > SCOPE_LIMIT && y <= 500],
  ['501–800 CE (Early Medieval)', (y) => y > 500 && y <= 800],
  ['801–1000 CE (Islamic Golden Age & Contemporaries)', (y) => y > 800 && y <= 1000],
  [`1001–${SECOND_SURVEY_LIMIT} CE (High Medieval through Ibn al-Khawwām)`, (y) => y > 1000 && y <= SECOND_SURVEY_LIMIT],
  [`1278–${THIRD_SURVEY_LIMIT} CE (Late Medieval & Renaissance)`, (y) => y > SECOND_SURVEY_LIMIT && y <= THIRD_SURVEY_LIMIT],
  [`After ${THIRD_SURVEY_LIMIT} CE`, (y) => y > THIRD_SURVEY_LIMIT],
];
const row = (c) => {
  const rawUnit = c.contents?.item_unit ?? '';
  const unit = fmtUnit(rawUnit);
  const items = Number.isInteger(c.contents?.approx_items) ? `${fmtNum(c.contents.approx_items)}${unit ? ` ${esc(unit)}` : ''}` : '';
  const itemTip = items && unit !== rawUnit ? ` title="${esc(`${fmtNum(c.contents.approx_items)} ${rawUnit}`)}"` : '';
  const titleHtml = byText.has(c.id)
    ? `<a href="texts/${esc(c.id)}.html"><strong>${esc(c.title)}</strong></a>`
    : `<strong>${esc(c.title)}</strong>`;
  return `<tr>
  <td class="date">${esc(fmtRange(c.composition))}${c.borderline ? ' <span class="muted">(borderline)</span>' : ''}</td>
  <td>${titleHtml}${c.languages?.length ? `<br><span class="muted">${esc(c.languages.map(fmtLang).join(', '))}</span>` : ''}</td>
  <td>${esc(TRADITION[c.region] ?? c.region)}</td><td>${esc(KIND[c.kind] ?? c.kind)}${c.status === 'partially-published' ? ' <span class="muted">(partial)</span>' : ''}</td>
  <td class="num"${itemTip}>${items}</td>
</tr>`;
};
const sources = `
<section>
  <h1>Sources</h1>
  <p>This catalog lists mathematical texts across all cultures from our completed ancient survey (up to and including
  Nicomachus of Gerasa, c.&nbsp;100&nbsp;CE), our completed second survey covering ${SCOPE_LIMIT}–${SECOND_SURVEY_LIMIT}&nbsp;CE
  (through Ibn al-Khawwām), and our completed third survey covering 1278–${THIRD_SURVEY_LIMIT}&nbsp;CE. Note that many
  print-only, manuscript-only, or copyrighted works could not be checked directly. Texts are grouped into three
  tiers—published, known but unpublished, and known but lost—and collapsed by date range, ordered oldest first by latest
  plausible date of composition.</p>
  <p class="catalog-controls"><button class="toggle-all" type="button">Expand all</button></p>
</section>
${TIERS.map(([name, f]) => {
  const xs = catalog.filter(f).sort(byDate);
  const groups = ERAS.map(([label, inEra]) => {
    const items = xs.filter((c) => inEra(c.composition.latest));
    if (!items.length) return '';
    return `<details class="era-group">
      <summary><span>${esc(label)}</span><span class="era-meta">${fmtNum(items.length)} ${items.length === 1 ? 'text' : 'texts'}</span></summary>
      <div class="table-wrap"><table><thead><tr><th>Date</th><th>Text</th><th>Tradition</th><th>Kind</th><th>Items</th></tr></thead>
      <tbody>${items.map(row).join('')}</tbody></table></div>
    </details>`;
  }).filter(Boolean).join('\n');
  return `<section><h2>${name} <span class="count">${fmtNum(xs.length)}</span></h2>
  ${groups || '<p class="muted">None cataloged yet.</p>'}</section>`;
}).join('\n')}
`;

// Schools page (generated from schools.yaml + live catalog/ and problems/).
const probById = new Map(problems.map((p) => [p.id, p]));
function eraPct(year, axis) {
  if (!axis?.length) return 0;
  if (year <= axis[0].year) return axis[0].pct;
  if (year >= axis[axis.length - 1].year) return axis[axis.length - 1].pct;
  for (let i = 0; i < axis.length - 1; i++) {
    const a = axis[i], b = axis[i + 1];
    if (year >= a.year && year <= b.year) return a.pct + ((year - a.year) / (b.year - a.year)) * (b.pct - a.pct);
  }
  return 100;
}
function renderSchoolTracked(list, heading) {
  if (!list.length) return '';
  const openItems = list.filter((p) => p.status === 'open');
  const formatItem = (p) => {
    const label = p.status === 'open'
      ? (p.source?.attribution === 'contested' ? 'Open · Contested' : 'Open')
      : STATUS[p.status];
    return `<li><a href="index.html"><strong>${esc(p.title)}</strong></a> <span class="badge ${esc(p.status)}">${esc(label)}</span>${p.lean?.statement ? ` <code>${esc(p.lean.statement)}</code>` : ''}</li>`;
  };
  const openBox = openItems.length
    ? `<div class="school-entries"><h3>${esc(heading)}</h3><ul>${openItems.map(formatItem).join('\n      ')}</ul></div>`
    : '';
  const settledCount = list.length - openItems.length;
  if (settledCount > 0) {
    return `${openBox}<p class="school-more"><a href="entries.html">Browse all ${fmtNum(list.length)} extracted entries →</a></p>`;
  }
  return openBox;
}
function renderSchoolStats(s, schoolProblems) {
  const openCount = schoolProblems.filter((p) => p.status === 'open').length;
  const settledList = schoolProblems.filter((p) => p.status !== 'open');
  const falseList = schoolProblems.filter((p) => p.status === 'false');
  const leanChecked = settledList.filter((p) => p.lean?.resolution).length;
  const pills = [];
  if (openCount) pills.push(`<span class="stat-pill open">${fmtNum(openCount)} ${s.era === 'ancient' ? 'open headline' : 'tracked backup'} ${openCount === 1 ? 'entry' : 'entries'}</span>`);
  if (settledList.length) pills.push(`<span class="stat-pill done">${fmtNum(settledList.length)} settled${leanChecked ? ` (${fmtNum(leanChecked)} in Lean)` : ''}</span>`);
  if (falseList.length) pills.push(`<span class="stat-pill pending">${fmtNum(falseList.length)} false</span>`);
  if (!pills.length) pills.push(`<span class="stat-pill pending">${s.era === 'ancient' ? 'Extraction pending' : 'Not yet cataloged'}</span>`);
  return pills.join('');
}

const ancientCatalog = catalog.filter((c) => !c._file.startsWith('catalog/survey-120-1277/') && !c._file.startsWith('catalog/survey-1278-1600/'));
const eraMeta = schoolsData?.eras ?? [];
const allSchools = schoolsData?.schools ?? [];
const schoolsByEra = new Map(eraMeta.map((e) => [e.id, []]));
for (const s of allSchools) {
  const texts = s.match ? ancientCatalog.filter((c) => matchSchool(c, s.match)).sort(byDate) : [];
  const textIds = new Set(texts.map((t) => t.id));
  const linked = s.match
    ? problems.filter((p) => p.source?.text && textIds.has(p.source.text))
    : (s.problem_ids ?? []).map((id) => probById.get(id)).filter(Boolean);
  const pub = texts.filter((c) => c.status === 'published' || c.status === 'partially-published').length;
  const unpub = texts.filter((c) => c.status === 'unpublished').length;
  const lost = texts.filter((c) => c.status === 'lost').length;
  const featured = (s.featured_ids ?? []).map((id) => textById.get(id)).filter(Boolean);
  schoolsByEra.get(s.era)?.push({ ...s, texts, pub, unpub, lost, schoolProblems: linked, featured });
}

const schoolTabsHtml = eraMeta.map((e, i) => {
  const list = schoolsByEra.get(e.id) ?? [];
  const sub = e.subtitle_mode === 'catalog'
    ? `${fmtNum(ancientCatalog.length)} cataloged texts · ${list.length} traditions`
    : (e.subtitle ?? '');
  return `<button class="era-tab" id="tab-${esc(e.id)}" role="tab" type="button" data-era="${esc(e.id)}" aria-selected="${i === 0 ? 'true' : 'false'}" aria-controls="panel-${esc(e.id)}">
      <span class="et-kicker">${esc(e.kicker)}</span>
      <span class="et-title">${esc(e.title)}</span>
      <span class="et-sub">${esc(sub)}</span>
    </button>`;
}).join('\n    ');

const schoolPanelsHtml = eraMeta.map((e, i) => {
  const list = schoolsByEra.get(e.id) ?? [];
  const timelineRows = list.map((s) => {
    const left = eraPct(s.bar[0], e.axis).toFixed(1);
    const width = Math.max(3, eraPct(s.bar[1], e.axis) - eraPct(s.bar[0], e.axis)).toFixed(1);
    const hasOpen = s.schoolProblems.some((p) => p.status === 'open');
    return `<a class="tl-row${hasOpen ? ' has-open' : ''}${e.show_counts ? '' : ' no-count'}" href="#${esc(s.id)}">
      <span class="tl-label">${esc(s.short_name)}</span>
      <span class="tl-track"><span class="tl-bar" style="left:${left}%;width:${width}%"></span></span>
      ${e.show_counts ? `<span class="tl-count">${fmtNum(s.texts.length)}</span>` : ''}
    </a>`;
  }).join('\n    ');
  const timelineHtml = `<div class="timeline">
    <div class="timeline-head"><span>${esc(e.timeline_heading)}</span>${e.show_counts ? '<span>Texts</span>' : ''}</div>
    <div class="timeline-axis ${e.show_counts ? 'has-count' : 'no-count'}" aria-hidden="true">
      ${e.axis.map((t) => `<span style="left:${t.pct}%">${esc(t.label)}</span>`).join('')}
    </div>
    ${timelineRows}
  </div>`;

  const filterHtml = e.id === 'ancient' ? `<div class="filter-bar" role="group" aria-label="Filter ancient schools">
    <button class="filter-btn" type="button" data-filter="all" aria-pressed="true">All schools (${list.length})</button>
    <button class="filter-btn" type="button" data-filter="headline" aria-pressed="false">Holds current headline</button>
    <button class="filter-btn" type="button" data-filter="problem-texts" aria-pressed="false">Worked problem texts</button>
    <button class="filter-btn" type="button" data-filter="algebra-geometry" aria-pressed="false">Geometry &amp; algebra</button>
    <button class="filter-btn" type="button" data-filter="number-theory" aria-pressed="false">Number theory &amp; combinatorics</button>
    <button class="filter-btn" type="button" data-filter="astronomy" aria-pressed="false">Astronomy &amp; calendars</button>
  </div>` : '';

  const cardsHtml = list.map((s) => {
    let statsBar = '';
    if (e.id === 'ancient') {
      const breakdown = [`${fmtNum(s.pub)} published`, s.unpub ? `${fmtNum(s.unpub)} unpublished` : null, s.lost ? `${fmtNum(s.lost)} lost` : null].filter(Boolean).join(' · ');
      statsBar = `<div class="school-stats"><span><strong>${fmtNum(s.texts.length)}</strong> texts cataloged (${breakdown})</span>${renderSchoolStats(s, s.schoolProblems)}</div>`;
    } else if (e.id === 'middle') {
      statsBar = `<div class="school-stats"><span>Outside current survey (after ${SCOPE_LIMIT}&nbsp;CE)</span>${renderSchoolStats(s, s.schoolProblems)}</div>`;
    }
    const detailsHtml = s.featured.length
      ? `<details class="school-texts"><summary>Flagship texts in our catalog (${fmtNum(s.texts.length)} total)</summary><ul>${s.featured.map((t) => `<li>${byText.has(t.id) ? `<a href="texts/${esc(t.id)}.html"><strong>${esc(t.title)}</strong></a>` : `<strong>${esc(t.title)}</strong>`}<span class="t-date">${esc(fmtRange(t.composition))}</span></li>`).join('')}</ul><p class="school-more"><a href="catalog.html">Browse full catalog →</a></p></details>`
      : (s.key_figures?.length ? `<details class="school-texts"><summary>Key figures &amp; milestones (${s.key_figures.length})</summary><ul>${s.key_figures.map((k) => `<li>${esc(k)}</li>`).join('')}</ul></details>` : '');
    return `<article class="school-card" id="${esc(s.id)}"${s.tags?.length ? ` data-tags="${esc(s.tags.join(','))}"` : ''}>
      <div class="school-head"><h2>${esc(s.name)}</h2><span class="school-span">${esc(s.span)}</span></div>
      <p class="school-medium">${esc(s.medium)}</p>
      ${statsBar}
      <p class="school-overview">${esc(s.overview)}</p>
      ${s.problem_types?.length ? `<ul class="topic-pills">${s.problem_types.map((t) => `<li>${esc(t)}</li>`).join('')}</ul>` : ''}
      ${s.example ? `<div class="school-example"><span class="ex-label">${e.id === 'modern' ? 'Milestone' : 'Representative problem'} · ${esc(s.example.source)}</span>${esc(s.example.text)}</div>` : ''}
      ${renderSchoolTracked(s.schoolProblems, e.id === 'ancient' ? 'Tracked entries on the site' : 'Tracked backup entries on the site')}
      ${detailsHtml}
    </article>`;
  }).join('\n  ');

  return `<div class="era-panel" id="panel-${esc(e.id)}" role="tabpanel" aria-labelledby="tab-${esc(e.id)}"${i === 0 ? '' : ' hidden'}>
  <p class="era-intro">${e.intro}</p>
  ${timelineHtml}
  ${filterHtml}
  ${cardsHtml}
</div>`;
}).join('\n');

const schoolsPage = `
<section>
  <h1>Mathematical Schools</h1>
  <p>A map of the major mathematical traditions across three eras—framed around our current headline (Nicomachus,
  c.&nbsp;100&nbsp;CE) and our oldest unambiguous backup (Goldbach, 1742)—showing what kinds of problems each school
  pursued and how they connect to the record.</p>
  <div class="era-tabs" role="tablist" aria-label="Historical eras">
    ${schoolTabsHtml}
  </div>
  ${schoolPanelsHtml}
</section>
`;

// Entries pages: an index of the source texts that have entries, and one page per text (RULES §2).
const natural = (x, y) => x.id.localeCompare(y.id, 'en', { numeric: true });
const textsWithEntries = [...byText.keys()].map((id) => textById.get(id)).sort(byDate);
const tally = (list) => ({
  n: list.length,
  open: list.filter((p) => p.status === 'open').length,
  yes: list.filter((p) => p.status === 'true').length,
  no: list.filter((p) => p.status === 'false').length,
  lean: list.filter((p) => p.lean?.resolution).length,
});
const entryRow = (c) => {
  const k = tally(byText.get(c.id));
  return `<tr>
  <td class="date">${esc(fmtRange(c.composition))}</td>
  <td><a href="texts/${esc(c.id)}.html"><strong>${esc(c.title)}</strong></a></td>
  <td class="num">${fmtNum(k.n)}</td><td class="num">${k.open ? fmtNum(k.open) : ''}</td><td class="num">${fmtNum(k.yes)}</td><td class="num">${k.no ? fmtNum(k.no) : ''}</td><td class="num">${fmtNum(k.lean)}</td>
</tr>`;
};
const listedAll = tally([...byText.values()].flat());
const uncatalogedCount = problems.length - listedAll.n;
const entriesPage = `
<section>
  <h1>Entries</h1>
  <p>This index lists the ${fmtNum(listedAll.n)} problems and claims recorded as individual entries across
  ${fmtNum(textsWithEntries.length)} of our ${fmtNum(catalog.length)} cataloged source texts—${fmtNum(listedAll.yes)}
  true, ${fmtNum(listedAll.no)} false, and ${fmtNum(listedAll.open)} open—with ${fmtNum(listedAll.lean)} verified in
  Lean.${uncatalogedCount ? ` (${fmtNum(uncatalogedCount)} later backup ${uncatalogedCount === 1 ? 'entry appears' : 'entries appear'} on the <a href="index.html">Problems</a> page.)` : ''}
  Only texts with individually extracted entries appear below; see <a href="catalog.html">Sources</a> for the full
  catalog of ${fmtNum(catalog.length)} texts. Up to ${SCOPE_LIMIT}&nbsp;CE we extract every individual problem, claim,
  and worked exercise exhaustively; for ${SCOPE_LIMIT}–${THIRD_SURVEY_LIMIT}&nbsp;CE we audit obtainable texts for open
  problems but record only representative settled propositions and notable false claims as individual entries rather
  than transcribing every routine solved textbook exercise. Texts are grouped by date range and ordered oldest first;
  entries marked "attribution not yet verified" come from a single pass through the text.</p>
  <p class="catalog-controls"><button class="toggle-all" type="button">Expand all</button></p>
</section>
${ERAS.map(([label, inEra]) => {
  const items = textsWithEntries.filter((c) => inEra(c.composition.latest));
  if (!items.length) return '';
  const k = tally(items.flatMap((c) => byText.get(c.id)));
  return `<details class="era-group">
    <summary><span>${esc(label)}</span><span class="era-meta">${fmtNum(items.length)} ${items.length === 1 ? 'text' : 'texts'} · ${fmtNum(k.n)} ${k.n === 1 ? 'entry' : 'entries'}</span></summary>
    <div class="table-wrap"><table><thead><tr><th>Date</th><th>Text</th><th>Entries</th><th>Open</th><th>True</th><th>False</th><th>In Lean</th></tr></thead>
    <tbody>${items.map(entryRow).join('')}</tbody></table></div>
  </details>`;
}).filter(Boolean).join('\n')}
`;
const textPage = (c) => {
  const list = byText.get(c.id).slice().sort(natural);
  const k = tally(list);
  const sameDate = (p) => p.date.earliest === c.composition.earliest && p.date.latest === c.composition.latest;
  return `
<section>
  <p class="muted"><a href="entries.html">← All entries</a></p>
  <h1>${esc(c.title)}</h1>
  <p>${esc(fmtRange(c.composition))} · ${fmtNum(k.n)} ${k.n === 1 ? 'entry' : 'entries'} (${fmtNum(k.yes)} true, ${fmtNum(k.no)} false${k.open ? `, ${fmtNum(k.open)} open` : ''}) · ${fmtNum(k.lean)} verified in Lean.</p>
  ${c.contents?.summary ? `<p class="muted">${esc(c.contents.summary.trim())}</p>` : ''}
</section>
<section>
${list.map((p) => card(p, false, !sameDate(p))).join('\n')}
</section>
`;
};

const notFound = `
<section class="hero">
  <p class="lede">This page does not exist.</p>
  <p class="year"><span class="num">404</span></p>
  <p class="year-note"><a href="/">The oldest open problem in mathematics</a> · <a href="/entries">Entries</a> · <a href="/schools">Schools</a> · <a href="/catalog">Sources</a></p>
</section>
`;

writeFileSync(join(OUT, 'index.html'), page('Oldest Open', home, 'home'));
writeFileSync(join(OUT, 'schools.html'), page('Schools · Oldest Open', schoolsPage, 'schools', 'schools'));
writeFileSync(join(OUT, 'catalog.html'), page('Sources · Oldest Open', sources, 'catalog', 'catalog'));
const rooted = (html) => html.replace(/(href|src)="(?!https?:|\/|#)/g, '$1="/');
writeFileSync(join(OUT, 'entries.html'), page('Entries · Oldest Open', entriesPage, 'entries', 'entries'));
mkdirSync(join(OUT, 'texts'), { recursive: true });
for (const c of textsWithEntries) {
  writeFileSync(join(OUT, 'texts', `${c.id}.html`), rooted(page(`${c.title} · Oldest Open`, textPage(c), 'entries', `texts/${c.id}`)));
}
writeFileSync(join(OUT, '404.html'), page('Not found · Oldest Open', notFound, null, null).replace(/(href|src)="(?!https?:|\/|#)/g, '$1="/'));
for (const f of ['style.css', 'favicon.svg', 'robots.txt']) copyFileSync(join(ROOT, 'site', f), join(OUT, f));
console.log(`built _site/ (index.html, entries.html, ${textsWithEntries.length} text pages, schools.html, catalog.html): headline ${head.map((p) => p.id).join(' + ') || 'none'}`);

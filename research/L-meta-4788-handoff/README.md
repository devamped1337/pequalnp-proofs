# L-meta-4788 — unsuccessful 61-gate search: research handoff

**Status: OPEN / UNSOLVED.** This is a negative-results and partial-progress archive, not an accepted proof or a submission to the project's proof checker. It preserves research conducted 26–29 November 2026 with Codex, so another researcher can build on it rather than repeat the same searches.

## Start here

1. Read [HANDOVER-28NOV.md](HANDOVER-28NOV.md) for the reconstructed Boolean problem, exact restrictions, early search ledger, and 48 historical Lean support reports.
2. Read [RESUME-29NOV.md](RESUME-29NOV.md) for the later conditional structural analysis, corrected ledger and explicit remaining proof obligations. **The erratum at the end is mandatory.**
3. Reproduce the modest constructive result using `python verify_boundary.py` (Python standard library only). The [61-gate candidate](candidate-61.json) is intentionally retained as a **failed** example. See [BOUNDARY-VERIFICATION.json](BOUNDARY-VERIFICATION.json).
4. Unpack the complete archive with `python unpack.py`. For just the notes and reproducible sources, run `python unpack.py --category sources-and-notes`. See [ARCHIVES.json](ARCHIVES.json) for exact sizes, parts, and SHA-256 checksums.

## Reconstructed mathematical target

The operational target uses 26 Boolean inputs, 13 points and 13 lines of the order-3 projective plane, with incidence when `(point - line) % 13 in {0,1,3,9}`. There are 52 incident pairs. The archived weak boundary consists of the 52 elementary positive assignments and 236 degenerate maximal-independent-set negatives; the full incidence function has 704 maximal-independent-set negatives.

The reconstructed witness target is a shared, acyclic two-output monotone AND/OR circuit of at most **60 binary gates**, where the two incomplete outputs together cover all required positives and both reject the required negatives. A final OR gives 61 gates. The exact official Lean declaration, revision, constants and gate conventions must still be checked before treating this as an upstream submission specification.

| Result | Evidence and qualification |
| --- | --- |
| 64-gate combined incidence circuit | Explicit point-star construction; the independent replay checks all 52 positives and all 704 maximal-independent-set negatives. |
| 61-gate near-miss | Rejects all 236 required negatives but misses exactly three incident pairs: (4,1), (9,8), (9,9). **Not a witness.** |
| Restricted fixed-star cores 1–3 | Recorded as exhausted within their stated normal-form restrictions; not unrestricted circuit impossibility. |
| Restricted Core 4 | Historical ledger retains 12,138 e6 and 145,184 e7 open jobs, with e8–e10 not closed. |
| Lean supporting evidence | Historical logs report 48 distinct support declarations with standard axioms only; they do not certify the entire search or an upstream theorem. |
| Later k43/k44 structural work | Handwritten conditional arguments and exact relaxed ledger replays, not new Lean-certified theorems or actual unrestricted UNSAT. |

The conservative structural ledger retains 226 geometry-option rows; a conditional 220-row ledger relies on the high-degree-four erratum. Later computations and notes after that index are present in the archive. No new unconditional closure is claimed. Timeouts and partial searches are not UNSAT.

## What was tried, and what remains

- Construction and resynthesis, weak-boundary and full-boundary checks, fixed-star projections, symmetry reduction and restricted shared-DAG enumeration.
- Exact or relaxed local search, support and guard capacity arguments, SAT/CNF instances, LRAT certificates, native C/Python enumerators, and Lean support lemmas.
- Conditional global structural casework using frontier coverage and mixed gates, with all later replays, audits and errata preserved.
- Next researchers should first recover the **exact upstream declaration**, independently audit the restrictions and reductions, and then focus on the unresolved Core 4 buckets or structural branches enumerated in the corrected index. A restricted closure is not a global lower bound.

## Evidence archives

All five archives extract into a common directory. `restricted/` contains the earlier constructive and fixed-star work; `structural/` the later analytic work; `history/` retains genuinely distinct superseded versions. Files with the same path and unchanged content in successive checkpoints are not repeated. The original checkpoints remain unmodified.

| Archive | What it contains |
| --- | --- |
| sources-and-notes | 988 mathematical notes, Lean, Python and C sources |
| audits-and-inputs | 661 JSON and text data files |
| sat-certificates | 30 CNF/LRAT inputs and certificates |
| solver-logs | 12,737 historical solver logs, including incomplete and superseded executions |
| superseded-snapshots | 37 distinct older versions for provenance |

The archive has **14,453 research records**. The compressed [record manifest](MANIFEST.jsonl.xz) gives each entry's provenance and SHA-256. Five files not specifically related to L-meta-4788 were left out. Private machine-path and archival-reference metadata were sanitized where detected; some old scripts may require dependency or local-path adjustments. Code is supplied as research evidence, not a reviewed production package. Read code before running it.

## Compute expenditure (context, not a proof metric)

Daily account-wide Codex token-activity totals retrieved on 29 November:

| Date | Reported tokens |
| --- | ---: |
| 26 November | 254,892,448 |
| 27 November | 104,373,685 |
| 28 November | 566,406,513 |
| **Confirmed subtotal** | **925,672,646** |
| 29 November | Not yet reported at the time of retrieval |

These are account-wide activity totals for the research period, not isolated per-lemma reasoning tokens, unique tokens, or a measurement of model compute cost. The fourth day was estimated colloquially at roughly the previous day's level; **the approximately 1.49 billion four-day figure is not a measured total**. The archive intentionally does not claim that every token was spent on this lemma.

The purpose here is to make partial results, counterexamples, failed searches and corrected assumptions reusable.

# L-meta-4788 — recovered mathematical handover (28 Nov 2026)

Historical text extracted from the earlier handover. Later analytic work and corrections are described in `RESUME-29NOV.md` and the main README.


L Meta 4788 Mathematical Research
Handover
Research handover, 28 November 2026

Recovered the compact checkpoint and the earlier constructive archive. The current result is a verified 64-
gate baseline and documented exclusions for three of four fixed-star six-point cores. No 60-gate two-output
witness, 61-gate final-OR witness or unrestricted impossibility proof was recovered. The live desk listing and
exact upstream Lean declaration were not independently accessible. The statement below is an operational
reconstruction, not a verbatim declaration.

## The Boolean problem
Use 26 Boolean inputs: points x₀,…,x₁₂ and lines y₀,…,y₁₂. Wire indices 0–12 are xᵢ and 13–25 are y ⱼ. In the
archived labelling, point i is incident to line j exactly when (i − j) mod 13 is in {0, 1, 3, 9}. This gives 52 edges of
the projective plane of order 3. The exact incidence function is F(x,y) = OR over incident (i,j) of (xᵢ AND y ⱼ).

The refutation search uses a partial boundary, not the full truth table of F. Accept each input that activates
exactly one incident pair. Reject the degenerate maximal independent sets. A maximal independent set (X,Y)
is degenerate here if X lies inside the set of points on some line, or Y lies inside the set of lines through some
point; empty sets satisfy containment. Other independent assignments are not separate required negatives
unless monotonicity forces them.

Recreate these rows without any archive: for every point subset X, take Y to be all lines incident to no point of
X, then replace X with all points incident to no line of Y. Deduplicate the closed pairs. This produces 704
maximal independent sets, of which 236 are degenerate. The required search boundary has 288 rows. Using
all 704 negatives instead gives 756 rows and tests equality to F by monotonicity.

## Recovered target and gate rules
The archived refutation target is a shared, acyclic, two-output circuit of at most 60 binary monotone AND/OR
gates. The union of the two outputs’ accepted positive rows must cover all 52; each output must miss at least
one positive, and both must reject every required negative. Adding a final OR gives a combined circuit of at
most 61 gates with two incomplete children. A combined circuit with an arbitrary last gate, or with one OR
child already covering all positives, is not by itself the required witness.

Fan-out is allowed and a shared gate is counted once. The archived candidate format sets 26=true and
27=false as evaluator input slots, followed by gate wires from 28; each triple is [operation, earlier wire, earlier
wire], 0=AND, 1=OR. Constants, duplicate operands and dead gates are simplified away in the local normal
forms. Confirm the official circuit type, constant convention and literal theorem before treating this
reconstruction as a submission specification.





## Constructive Baseline and Restricted Model
## Independently checked circuits
A valid 64-gate combined construction is the OR of all 13 point stars, each xᵢ AND the OR of its four incident
lines. Each star costs four binary gates and the final aggregation costs 12, giving 13×4+12=64. I reconstructed
it and verified all 52 incident positives and all 704 maximal independent negatives. Grouping the stars into
two nonempty sets gives a 63-gate two-output baseline; both outputs are incomplete.

I independently evaluated 4788-native-611.json from the earlier archive. Its 61 gates miss exactly (point, line)
= (4,1), (9,8), (9,9), with zero acceptances among the 236 required negatives. It is not a witness. The earlier
constructive memo also records 69-gate non-star combined networks meeting the required boundary while
accepting independent inputs outside it. Those are experiments with the weaker boundary, not
improvements on 64 or proofs.

## What the fixed star reductions assume
Freeze the stars for 13−k unselected points and replace the k selected stars by one local network on an OR
branch. Paying four gates per outside star and one OR join per outside star leaves 61−5(13−k)=5k−4 local
gates. Offer each nonempty line-subset OR of an outside star as a free helper, projected onto the surviving
inputs. Grant these helpers independently: it relaxes the actual cost and availability of shared computations.
Project boundary rows, remove dominated negatives, and delete compulsory degree-one line variables; the
archived zero-wire accounting charges at least one removed gate per such raw variable.

Core and selected     Removed                Raw / offered         Edges / false          Cap
points
1: 0,1,2,3,4,5        6                      13 / 16               18 / 30                20
2: 0,1,2,3,4,6        3                      15 / 25               21 / 41                23
3: 0,1,2,3,4,9        5                      14 / 20               19 / 33                21
4: 0,1,2,3,6,7        0                      17 / 42               24 / 52                26
All four start from a 26-gate six-point budget. Cores 1, 3 and 4 have exact projected incidence semantics. For
Core 2 I checked every one of the 2¹⁵ surviving assignments against archived P and F rows: the only undecided
mask is 42,467,354, wires {1,3,4,19,23,25}, i.e. points {1,3,4} and lines {6,10,12}. The two monotone
completions set that row false (graph) or add it as a minterm (exception). A weak-boundary exclusion can
cover both without being two independent searches.

For k=5 the earlier ledger documents closure of all three same-side fixed-star geometries at cap 21. Its final
exception, orbit 2 on {0,1,2,3,6}, reduces after three compulsory deletions to a 13-raw-pin, 17-edge graph at
cap 18. The recorded audit covers 127 budget/topology classes and 8,368 canonical multiset cases, plus the
separate raw-once support census. This is not a claim about arbitrary circuits.





## Search Accounting and Open Families
## How the normal form is enumerated
Choose a minimum live circuit, with the sharing and repetition tie-breaks appropriate to the reduction.
Separate the DAG into a root formula and topologically ordered shared-definition formulas. Each use of an
earlier definition is a label occurrence. If r is the number of compulsory raw pins, e counts extra raw leaf
occurrences (direct repeats plus free helper uses), and s = Σ(u−1) over shared labels of fan-out u, then g =
r−1+e+s. The proof is to count the leaves of the root and definition trees, then subtract one for each tree. The
excess caps for Cores 1–4 are 8, 9, 8 and 10 respectively.

The archive partitions by raw-pin multisets modulo symmetries, ordered fan-outs and context allocations.
Exact or favorable Boolean signatures track acceptance of required positives and rejection of required
negatives. One-bit private interfaces, private AND/OR splits, fresh-support bounds, vertex-cover and disjoint
resource packing, and cut conflict antecedents supply necessary conditions. A failed sufficient heuristic does
not justify rejection. The old grouped cache could reuse state after a timeout: use only the corrected ledger,
not raw UNSAT totals from those logs.

## Cutguard checkpoint
Restricted family                                       Recorded closure or remaining
Core 1                                                  Complete at normalized cap 20
Core 2                                                  Complete through e9, including both weak-boundary
                                                        completions
Core 3                                                  Complete at normalized cap 21
Core 4 through e5                                       Closed
Core 4 e6                                               12,138 of 67,365 residual jobs open: 88 with 3 labels,
                                                        12,050 with 4
Core 4 e7                                               145,184 of 255,248 open: 59,285 with 2 labels, 85,899
                                                        with 3
Core 4 e8 to e10                                        Within the arithmetic cap; no completed coverage
                                                        claimed in the final ledger
I independently read the unresolved ID arrays from 4788-conservation-final-coverage.json and matched each
e6/e7 ID to its indexed plan entry; the counts by number of labels agree with 4788-cutguard-progress-
audit.json. This checks the saved records and counting, not the truth of every solver result. Relative to the
resume checkpoint, cutguard records 21,658 new distinct exclusions (20,694 in Core 4 e6 plus 964 in Core 2
e8/e9).

For aggregate closure of a hard case, match the exact inputs, case ID, tuple and fan-out vector; match the full
ordered first-context lists across solver variants; verify hashes and complete disjoint ranges of successful
FIRSTDONE events. Interrupted contexts, TIMEOUT, OPEN and partial diagnostic partitions do not prove
UNSAT. The final e8 holdout was case 2942, context 125, where a wider requirement-filtered first-definition
frontier unblocked the run. Rootcube is experimental and not credited.





## Lean Evidence and Proof Obligations
## What Lean did and did not check
I counted 48 distinct named axiom reports in saved Lean logs without errors, deduplicating repeated reports.
The union of reported dependencies was propext, Quot.sound and Classical.choice; no sorryAx or custom
axiom appeared in those reports. I did not rerun Lean. The sources and logs establish the shape of the
supporting proof work; these reports do not certify the full circuit reductions, native search or exact
upstream statement.

The useful layers are: Alias and Fresh for private toggles, one-bit fingerprints and support walks; PrivateSplit
and Endpoint for private graph cuts and guard capacities; Conservation and Dominance for counting singleton
resources and safe substitutions; Conflict, Budget, Spare and Saturated for complete partitions and optimistic
guard packing; RootForces, SingleRoot and OptimisticPack for required signals and relaxed packing; PureFilter
and CutGuard for spare separation and cut antecedents.

The five newest audited statements are PureFilter.guardfree_nonresource_pure and
spare_row_deficit_forces_pool, and CutGuard.shrink_missing, retained_support_still_missing and
repair_requires_omission. The five distinguish a necessary pruning condition from an answer to the original
theorem. The appendix lists all 48 report names.

## Recovering the proof thread
1. For a constructive refutation, recover the exact desk declaration and revision first. Build a ≤60-gate two-
output DAG and verify topology, 52 edge positives, 236 required negatives and incompleteness of both
output branches. Do not replace the weaker boundary with all 704 negatives as a requirement. Check the
witness under the official definitions before calling it a result.

2. For the restricted lower-bound route, the smallest remaining ledger bucket is Core 4 e6 with three labels
(88 cases); then the four-label e6 bucket and e7. Preserve original plan indices and only combine evidence
with identical ordered first-context censuses and exact inputs. Full-cap closure would also require treating
e8–e10 (or a proof that they cannot arise under the chosen normal form).

3. For an unrestricted lower bound, prove that an arbitrary putative witness is covered by the chosen
decompositions or find a separate global obstruction. Even a closed Core 4 does not prove a general lower
bound: mixed orientations, more than six replaced stars, and DAGs without fixed outside stars are not
covered merely by the local enumeration. Formalization also needs proofs of the graph projection,
normalization, complete enumeration or certified encoding, and the link to the literal theorem.

## Archival materials
Latest compact cutguard archive

Earlier constructive archive with input generator and near-miss circuit

Start with 4788-cutguard-notes.md, 4788-six-structural-notes.md and 4788-cover-complete-notes.md. Read
the final coverage JSON alongside the matching 4788-larger-cover-orb4-e{6,7}-plan.json files. No archived
code was executed; neither archive was modified. No repository changes, lease actions or PRs.





## Appendix of Lean Axiom Reports
Names from successful saved axiom reports, grouped by source namespace. This is an index of 48 supporting
declarations, not a list of theorems settling L-meta-4788.

Alias (8): active_context_value, literal_and_cover, literal_or_safe, negative_fingerprint, no_private_module,
private_toggle_conflict, pull_safe, toggle_forces_zero
Budget (2): disjoint_resource_budget, same_pool_separates
Conflict (3): conflict_persists, cut_conflict_persists, omitted_antecedent
Conservation (3): accepts_requires_atom, net_resource_gain, target_capacity_union
CutGuard (3): repair_requires_omission, retained_support_still_missing, shrink_missing
Dominance (2): negative_replacement, positive_replacement
Endpoint (5): accepting_singleton_path, crossing_accept, future_root_capacity, leaf_capacity, or_path_factor
Fresh (4): extension_forces_safe, forced_conflict, terminal_bound, walk_bound
OptimisticPack (1): packing_relaxation
PrivateSplit (4): and_private_neighbor, and_split_private_pair, or_private_positive, or_split_private_edge
PureFilter (2): guardfree_nonresource_pure, spare_row_deficit_forces_pool
RootForces (2): required_member, sole_separator
Saturated (4): all_and_true_implies_output, false_requires_and, toggle_requires_and,
zero_guards_nonresource
SingleRoot (2): mandatory_singleton, singleton_row
Spare (3): deficit_excludes_nonresource, nonresource_requires_spare, zero_guard_spare

## Source integrity
Compact checkpoint: 51,857,245 bytes, 13,186 ZIP entries. SHA-256:
90f01f27ff23fb18b76f1db3f39acb03085d8e7a14d681aefa23cfbd446be561






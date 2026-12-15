# Campaign ledger

Multi-pass campaign state. Rule: a problem is parked only when its ladder is complete or a
pass ended at a documented barrier (what was tried, measured scaling, what unblocks it).
[FORGE] = deferred to the end-of-month credit window. Full ladder definitions live in the
session plan; criteria are restated here at completion time.

| # | Problem | Pass | Status | Outcome / criterion met |
|---|---------|------|--------|-------------------------|
| 0 | Tooling | P0 | done | networkx 3.6.1 ✓ (trees(7)=11); pysat+cadical153 ✓ UNSAT+proofs; nauty 2.8.9 via WSL user-space deb extract, geng gated (conn8=11117, cubic8=5, cubic10=19) |
| 1 | Integer complexity | IC-1 statement+proofs | done | Selfridge, n ≤ 9, defect layer, axiom-clean |
| 1 | Integer complexity | IC-2 table | done | exact to 2^32, k ≤ 32, 4 gates, reproduced |
| 1 | Integer complexity | IC-3 defect API | done | defect_mul_le subadditivity + Altman's k≤48 stability theorem stated verbatim (altmanStability); criterion met |
| 1 | Integer complexity | IC-4 Altman instantiation | done (bounded) | all 350 pairs 2^k·3^ℓ ≤ 2^32 satisfy ‖2^k3^ℓ‖ = 2k+3ℓ (k≤32, ℓ≤20), 442 s. Instantiation not reproduction: Altman is uniform in ℓ and reaches k=48 via low-defect polynomials; table-extension cannot close that (ℓ unbounded) ⇒ IC-5 needs the defect machinery |
| 1 | Integer complexity | IC-5 k=49+ [FORGE] | queued | — |
| 2 | Separating words | SW-1 Lean reduction | done | accept-set irrelevance, sep≤n+2, sep≥2 |
| 2 | Separating words | SW-2 exact table | done | n ≤ 30, Tran reproduced (n ≤ 18), √-law killed at 28. **Correction 2026-09-13:** n = 19..30 is not new. Bulatov, Karpova, Shur, Startsev (E-JC 24(3) (2017) #P3.35, doi:10.37236/6450) Prop 14 gives Sep(15..40) = 5 over lengths ≤ n, which implies sep(n) = 5 for 18 ≤ n ≤ 40 and the √-law failure at 28. What this pass has is an independent, certificate-backed reproduction |
| 2 | Separating words | SW-3 OEIS package | done | oeis_draft.txt + oeis_b_draft.txt in computations/separating_words; submission itself is a user action (needs an OEIS account). 2026-09-13: both drafts now cite BKSS Prop 14 (values through n = 40 follow from it) |
| 2 | Separating words | SW-4 formal sep values | done | sep 1 = 2 and sep 4 = 3 kernel-proved (no native_decide) via a second reduction eliminating the Set accept field. No earlier formal sep values found in GitHub code search, formal-conjectures or local Mathlib (scope of the search, not a priority claim; was "first formal sep values as far as determinable") |
| 2 | Separating words | SW-5 N(k) formula | **RETRACTED 2026-09-13** | The conjecture N(k) = 2k-3+lcm(1..k), so N(5) = 67, is **false**. Bulatov, Karpova, Shur, Startsev, Electron. J. Combin. 24(3) (2017) #P3.35, doi:10.37236/6450, arXiv:1609.03199, Thm 8: an identity of T_k of length 2lcm(1..k-1)+6(k-1), at k = 5 a length-48 pair no 5-state DFA separates, so N(5) <= 47 (checked: `python bkss_identity.py`, 0 of 166,152 canonical <= 5-state functions separate it). The "NEW: exact on N(1..4)" claim was not new: BKSS Remark 7, and it also follows from Tran Table 1 + DESW Thm 1. The 2-block and 3-block scans only located BKSS identities (3) and (4); the length-48 identity is in neither family. In print: 40 <= N(5) <= 47 (BKSS Prop 14, Thm 8); BKSS Conjecture 10 implies N(5) = 47. Survives: N(5) <= 67 and not_suffStates_five_68, true but not tight. Original row status was "done - result" |
| 2 | Separating words | SW-6 DESW in Lean | done | iterate_eq_add_of_card_le (iterates of any endofunction of a k-element type are eventually periodic: preperiod <= k-1, period <= k, so f^[a] = f^[a+L] for a >= k-1) + not_separates_block_shift (DESW Thm 1) + not_suffStates_five_68 (**5 states do not suffice at length 68**; true, not tight: BKSS Thm 8 gives 48). Added 2026-09-13: not_separates_bkss + not_suffStates_five_48 (BKSS Thm 8 transcribed from their proof) and suffStates_succ / suffStates_mono / lt_sep_of_not_suffStates / six_le_sep_48 (sep 48 >= 6). `#print axioms` for every public theorem saved 2026-09-13 in computations/separating_words/axioms.txt: all 21 (15, plus the 6 added 2026-09-13) depend only on propext, Classical.choice, Quot.sound (or a subset), so "axiom-clean" holds. No earlier formalization of this lower bound found in GitHub code search, formal-conjectures or local Mathlib (scope of the search, not a priority claim; was "first formalization as far as determinable"). The 2026-09-13 identity search (PREPRINT-OUTLINE section 6b) then found earlier Lean work that code search does not index: Nicol, jn1z/FurtherRemarks (2026-08-31: unary lcm identity for DFAs, a separating-words lower bound) |
| 3 | Erdős–Gyárfás | EG-1 source-verify records | done | folklore-17 debunked (no primary source; Royle checked ≤ 15); real records: general ≥ 32 (Balaji 2026 unrefereed), cubic ≥ 30 (Markström 2004), cubic bipartite ≥ 60 (Tranquilli 2026); README table sourced |
| 3 | Erdős–Gyárfás | EG-2 baseline repro | done | Markström n=24 reproduced exactly (4 no-C4-no-C8 among 9,467,449 C4-free cubic; 0 cex); general lane verified through n=17 (34.7M graphs at 17, 0 cex) ⇒ counterexample ≥ 18 by our method; curves measured, barriers documented |
| 3 | Erdős–Gyárfás | EG-3 extension [FORGE] | queued | target: cubic n = 30 via res/mod-parallel geng (beats peer-reviewed record) |
| 3 | Erdős–Gyárfás | EG-4 Lean lemmas | done | sweep_reduction (C4-free restriction justified) + exists_cycle_of_two_le_degree; axiom-clean; criterion (≥ 2 real lemmas) met |
| 4 | EP #414 | TT-1 stream census | done | ALL starts ≤ 10^8 merge into the single stream of 2 (H* = M + 0.18%); parity mechanism instrumented; 5 gates + 4 negative controls; census m ≤ 30 equals Lean witnesses exactly |
| 4 | EP #414 | TT-2 Lean structure | done | lt_step, step_add_two_le, merged_of_eq; τ odd ⟺ square proved (odd_card_divisors_iff_isSquare, absent from mathlib — upstreamable) + step parity preserved off squares / flipped at squares; axiom-clean |
| 4 | EP #414 | TT-3 merge theorems | done | merge_pairs_upTo30: all pairs 2 ≤ m,n ≤ 30 merge, kernel decide, no native_decide; first machine-checked EP #414 instances as far as determinable |
| 5 | Superpermutations | SP-1 Houston word in Lean | done | L 6 ≤ 872 proved; single native_decide axiom (720-perm check), length kernel-checked, word independently Python-verified |
| 5 | Superpermutations | SP-2 SAT calibration n=5 | done (barrier) | encoder gated on L(1..3) ± sym + negative control; reproduces L(4)=33 (UNSAT@32 54 s). n=5 L=149 (easiest rung) abandoned after 22.6 CPU-hours at 99.5% — a >1500x jump from n=4. Curve is a wall |
| 5 | Superpermutations | SP-3 871 verdict [FORGE] | DROPPED | dead by this route: if the easiest n=5 UNSAT is unreachable, n=6/871 is not a compute-budget problem. Reopen only with a Chaffin/TSP-style encoding, not a bigger machine |
| 6 | Antimagic | AM-1 sweep | done | conjecture verified for ALL connected graphs ≤ **11** vertices (1,018,690,328 of 1,018,690,329 graphs labeled, the other is K₂; 1,006,700,565 at n=11 alone in 7.9 h; labelings independently verified; K₂ refuted by exhaustion); no published sweep found; n=12 (164 bn) needs a compiled checker |
| 6 | Antimagic | AM-2 Lean families | done | stars AND paths antimagic, both axiom-clean; cycles remain as stretch |
| 6 | Antimagic | AM-4 paths in Lean | done | isAntimagic_pathGraph (m ≥ 2), axiom-clean: two-case labeling (left-to-right, last two swapped when m odd) + path incidence lemmas added to PathFacts (endpoint/interior). Construction was verified to m ≤ 400 before proving; the false left-to-right draft was reverted, not sorry'd |
| 6 | Antimagic | AM-3 hard subcase | done | 426 spider families ≤ 16 vertices all antimagic on the FIRST restart; subdivided stars pushed to 321 vertices need ≤ 3 restarts. No computational difficulty exists in the theoretically hard subcase → next pass should be Lean proofs for these families, not more search |
| 7 | Graceful | GT-1 repro | done | all trees ≤ 18 vertices verified graceful (123,867 at n=18; A000055 gate; independent verifier; exact fallback never needed); curve measured — mid-20s need compiled climber [FORGE]; Fang's 35 stands |
| 7 | Graceful | GT-2 feasibility [FORGE] | scoped | C port of the ~60-line climber is the unblock; cost memo in RESULTS.md |
| 7 | Graceful | GT-3 Lean families | done | stars AND paths graceful (isGraceful_pathGraph via the zigzag labeling; needed a sum-free parity argument + a DecidableRel instance for mathlib's pathGraph); both axiom-clean |
| 8 | W(2,7) | VW-1 Lean certificates | done | ¬HasVdW 2 7 3703 and ¬HasVdW 2 6 1131 machine-checked (one native_decide each); Heule's public certs found one cell short of published records, full-length reconstructed via phase+boundary-flip and independently verified; conditional W-bounds pending vdW theorem (absent from mathlib) |
| 8 | W(2,7) | VW-2 record attempt | queued | — |
| 9 | Odd covering | OC-1 Lean API | done | IsCovering + finite-check reduction (period lemma) + classic 5-congruence system verified by decide + not-odd sanity; axiom-clean; density lemma deferred to OC-2 |
| 9 | Odd covering | OC-3 SAT over survivors | superseded by OC-4 | L ≤ 20,000: 1,513 density-dead, 2 SAT-refuted (945, 2205), 41 undecided at 2e6 conflicts, 0 coverings ⇒ any odd covering with lcm ≤ 20k has lcm among 41 named shapes. Budget is the wall (85 s → 984 s per shape); 10× budget ≈ 1–2 machine-days [FORGE]; OC-4 = CRT-aware search or ILP |
| 9 | Odd covering | OC-2 shape search | done | rigorous density screen kills 97.5% of admissible shapes L ≤ 200k (15,165 of 15,556) with no search; 391 survivors, tightest at density 1.0002; gates corrected two of my own wrong assertions (density IS satisfiable; CRT overlap is the obstruction); B&B barrier documented → OC-3 = SAT/ILP on survivors |
| 9 | Odd covering | OC-4 coprime screen | **done — result** | **No odd covering system has lcm ≤ 10^6** (1,996 odd abundant candidates, 49 s, ZERO search). Choice-free criterion: for pairwise coprime T, CRT makes their classes independent, giving D ≥ Σ_T 1/m + ∏_T(1−1/m); with T = primes this is exactly Σ 1/φ(m) ≥ 1 over non-prime divisors. Strengthened by coprime-GROUP partitioning (sound for ANY partition). Closes all 41 shapes OC-3 left open in 3.5 h of CDCL. 8 gates incl. 71 coverable sets with zero false fires; counting step formal in Lean (card_le_sum_of_covers_period). Sweep to 10^7 kills 20,649/20,661 (99.94%): any odd covering with lcm ≤ 10^7 has lcm among 12 named values, all 3·5·7·11·13 with extra powers/one extra prime |
| 9 | Odd covering | OC-5 closed form + reach | **done — result** | Criterion has a closed form (Σ1/φ over divisors is multiplicative): g(L) = ∏(1+S(p,e)) − 1 − Σ1/(p−1). Since S(p,e) < p/(p−1)², g is bounded by g_sup(primes(L)) — turning finite checks into **infinite families**: **no odd covering has lcm 3^a·5^b·7^c·13^d, for ANY exponents** (g_sup = 0.9912), likewise 3^a5^b7^c and 3^a5^b11^c. Ceiling is explicit: g_sup({3,5,7,11}) = 1.0286 ≥ 1, unreachable by any amount of compute — and all 12 survivors below 10^7 are divisible by 11 |
| 9 | Odd covering | OC-6 screen in Lean | done | Engine machine-checked, all axiom-clean: card_class_eq (exact L/m count), **card_inter_coprime** (two coprime classes meet in exactly L/(m₁m₂) — forced by CRT regardless of residues), card_le_sum_sub_overlap (the screen: budget must cover L + L/(m₁m₂)), not_covers_of_budget_lt (applied form). L=945 falls to 945+63 > 975, one line vs CDCL's 47 s |
| 10 | Subset sums | DS-1 repro | done | Conway–Guy verified distinct exactly for ALL n ≤ 31 (blocked saturating DP, 10.4 GB at 31; n=32 barrier documented); gated vs brute force + negative controls; ratios 0.255→0.2427 reproduce the 0.23513 march |
| 10 | Subset sums | DS-2 search | queued [FORGE] | beat Bohman 0.22002 |
| 10 | Subset sums | DS-3 Lean witness | done | conwayGuy16: distinct subset sums, max 17305 < 2^15 (one native_decide, Python-cross-verified) |
| 11 | Erdős–Moser | EM-1 Moser odd-k in Lean | **done** | **no_solution_odd**: for every odd k >= 2 there is NO solution with m >= 2, axiom-clean. Second pairing i <-> (m-1)-i gives (m-1) | 2*sum alongside m | 2*sum; coprimality => m(m-1) | 2m^k => m-1 | 2 => m <= 3, and m=2,3 fail by hand. Classical n(n+1)/2 | sum i^k for odd k, in the form the equation needs. With k_eq_one_case this settles every odd exponent |
| 11 | Erdős–Moser | EM-2 GMZ repro | done | Theorem 2 reimplemented from the paper; ALL 11 reachable rows of Table 1 reproduced exactly (j, a_{j+1}, q_j to 7 s.f., q mod 6, violating prime incl. p=56131 at N=2^8·3^2). Key soundness point: partial checking of condition (d) can only weaken the bound, never invalidate it. Reached m > 6.87e61316 (N=768) and m > 2.64e450 unconditionally; 8 gates incl. a negative control and rediscovery of Mirimanoff prime 11 |
| 11 | Erdős–Moser | EM-3 record [FORGE] | scoped (barrier) | bound scales 10^(0.515r); GMZ used r≈3e9, this reaches r≈1.4e5. Quadratic Euclid is the wall — the paper switched to recursive HGCD to pass 10^(10^8). Needs a subquadratic CF extractor + billions of digits of log 2, i.e. a different program, not more --digits |
| 12 | Lehmer | LT-1 Lean lemmas | done | 4 lemmas axiom-clean: odd, squarefree, no-semiprime, ω ≥ 3 for composite solutions (Lehmer 1932's first bound); criterion (≥ 3 lemmas) exceeded |
| 12 | Lehmer | LT-2 sweep | done | no composite solution below 10^9 (7 h); the 50,847,535 solutions found equal π(10^9)+1 exactly — an independent confirmation that only 1 and the primes qualify |
| 12 | Lehmer | LT-3 ω bound [FORGE] | queued | — |

Cycle 1 order: 3 → 4 → 5 → 8 → 6 → 7 → 12 → 9 → 10 → 11, IC/SW passes interleaved as
background permits. Cycle 2 = all [FORGE] under credits. Cycle 3 = re-verify, promote, repeat.

## Session report 2026-12-14

Proved and kernel-checked this session:

* **EM-1 (Erdős–Moser, odd k) closed.** `no_solution_odd`: for every odd k >= 2
  there is no solution with m >= 2. Second reflection i <-> (m-1)-i gives
  (m-1) | 2S alongside m | 2S; coprimality forces m-1 | 2, so m <= 3, and both
  survivors fail. Moser's 1953 result; the formalization looks new.
* **OC-4/5/6 (odd covering).** Screen with no free choices in it: no odd
  covering has lcm <= 10^6 (1,996 candidates, 49 s, zero search). Closed form
  gives infinite families (no lcm of the form 3^a 5^b 7^c 13^d) and a proven
  ceiling at prime support {3,5,7,11}, which explains the twelve survivors
  below 10^7. Engine formalized: `card_inter_coprime`,
  `card_le_sum_sub_overlap`, `not_covers_of_budget_lt`.
* **SW-5/6 (separating words).** DESW 2011 Theorem 1 re-derived (attributed,
  not claimed) and formalized: `iterate_eq_add_of_card_le`,
  `not_separates_block_shift`, `not_suffStates_five_68`. Tightness on all four
  known N(k) values gives the conjecture N(k) = 2k-3+lcm(1..k), so N(5) = 67.

Writeups now in `proofs/`, linked from the README sections:

| file | result |
|---|---|
| `proofs/erdos-moser-odd-k.md` | odd exponents settled |
| `proofs/odd-covering-forced-overlap.md` | coprime overlap, lcm <= 10^6 |
| `proofs/separating-words-block-shift.md` | block shift, N(k) conjecture |

Needs Brett's decision before any outside channel (OEIS, erdosproblems, arXiv,
wukoric.com): the N(k) tightness conjecture, the odd-covering lcm <= 10^6
result, and the infinite families. Each is already in the README, which went
in before this flag; nothing has gone anywhere else.

Also fixed: README had two sections headed "9. Odd covering systems". The
older one is now a subsection under the current result.

Next pass: VW-2 (W(2,7) lower bound) is the only non-FORGE attack pass left;
AM cycles is a stretch family. Everything else is FORGE-deferred compute or a
documented barrier.


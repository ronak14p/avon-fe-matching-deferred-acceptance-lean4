# The price of a receiver’s rank gain

The manuscript is in [main.pdf](main.pdf). Its main quantitative result is Theorem 9. The exact Lean types and axiom dependencies are in [assumptions.tsv](assumptions.tsv) and [axioms.txt](axioms.txt). Sections 11 and 12 give the human-readable assumption record.

## Build

Use Bash, Python 3.10 or later, Lean 4.33.1, Mathlib v4.33.1 at the locked revision, Tectonic 0.17.0 with its bundle cached, Poppler, qpdf and GNU coreutils. The local setup reuses an existing Lake package cache. In a fresh copy, use the pinned toolchain and populate the locked dependencies and Mathlib cache with Lake before building. The typesetter uses cached resources only.

Run `./build.sh` here. The script compiles the library, regenerates the theorem inventory and receipts, reruns the finite checks and typesets with a fixed epoch. It checks the PDF structure, layout diagnostics, page count and local identifiers. It verifies all package files against SHA256SUMS.txt and detects extra files. The manifest excludes itself and Lake's local cache directory. Byte identity is scoped to the pinned local toolchain and bundle.

Run `python3 verify.py` separately for the standard-library-only enumerator. It regenerates both TikZ figures and sends its receipt to standard output. Assertions must remain enabled. The Python checks use direct proposal queues and assignment enumeration. They provide independent evidence outside the Lean proof boundary.

## Source map

| Source | Contents |
| --- | --- |
| Market.lean | Strict positive scores, individual rationality, cutoff states, proposal histories, finite termination and stability |
| Structure.lean | Opposition, matched agents, join and meet closure, extremal order and uniqueness |
| Capacity.lean | Seat ownership and quotas, hospital blocks, vacancy and roster invariance |
| Incentives.lean | Blocking lemma, DA optimality and pessimism, coalition and individual strategy-proofness |
| Bounds.lean | True revaluation, global block count, rank bound, exact family and attainable tradeoffs |
| Matching.lean | Root module, minimal receiver manipulation and impossibility for stable rules |
| Audit.lean | Generated print and check commands for every theorem |

The formal mechanism is a relation on terminal runs. Seats refine hospital positions. The roster theorem uses contiguous hospital blocks and shared acceptability. Receiver welfare refers to individual seats. The impossibility witness permits truncation. The gain formula uses consecutive scores at the central seat and the gap counts true blocking pairs. No results are asserted for transferable utility, couples or complementary bundles.

## Scope and overlap

The read-only local inventory had 84 catalog entries and 21 earlier research directories through the previous wave. A search of the catalog and earlier manuscripts and sources found no paper on deferred acceptance, stable matching markets, the blocking lemma or rural hospitals. Incidental uses of matching in graph domination, production and quantile arguments address different problems. The other four contemporaneous project topics were also distinct. This is a local scope check.

The literature contains prior Lean proofs of classical matching results, including [CSLib Frontier on incomplete incentives](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/StableMatching/Incomplete/Incentives.html) and [many-to-one matching](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/StableMatching/ManyToOne.html). [Vaish and Garg](https://ijcai.org/Proceedings/2017/62) study stability under manipulation. The proposed contribution is the fixed-market family with exact blocker identities at every positive gain. The literature check does not certify global priority. The package is standalone and makes no claim of upstream integration.

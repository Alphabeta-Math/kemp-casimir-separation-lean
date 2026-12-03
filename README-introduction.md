## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: native Steps 2–4; all 17 endpoints; Step 5 remains deferred.

AI-assisted research draft of an argument for Kemp’s Conjecture 1 on half-BPS charge separation. The English proof is in [paper/kemp-casimir-separation.pdf](paper/kemp-casimir-separation.pdf), with [editable TeX](paper/kemp-casimir-separation.tex). Independent proof, exact counterexample searches, source corrections, and Lean-supplier checks are retained in [evidence/research](evidence/research).

The public article, English PDF, TeX, and selected Lean sources and verification records are available at [getcurious.cc](https://getcurious.cc/articles/math-kemp-casimir-separation). The GitHub research repository remains private. See the [publication receipt](evidence/getcurious-publication.json) for the deployed site commit and live-file hashes. The current PDF adds the requested AI usage disclaimer and ticked Lean verification label. Original freeze and publication receipts describe their historical snapshots; the editorial revision receipt maps the new English file hashes to the unchanged mathematics and Lean sources.

The requested native Lean workflow Steps 2–4 are complete: all 17 endpoints compiled and passed the axiom audit, and the continuing coordinator verified their compiled dependency links. `deferCloseout` deliberately stops before Step 5; the full-workflow `state.complete` flag therefore remains false.

The project-local launcher uses GPT-6.1 Sol/high and at most three concurrent worker processes, as requested. mathlib, physicslib, and the owner’s string-diagram Lean proofs are authorized for reuse. The current proof’s decisive step is a real-list sign-variation lemma; no indispensable use of the diagram calculus is claimed.

**Steps 2–4 verified; Step 5 deferred.** [Main Lean theorem](Proofs/KempChargeSeparationBound.lean) · [Verification report](VERIFICATION.txt) · [Evidence hashes](verification-summary.json).

[Article](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/raw/main/paper/kemp-casimir-separation.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/kemp-casimir-separation-lean/blob/main/paper/kemp-casimir-separation.tex)

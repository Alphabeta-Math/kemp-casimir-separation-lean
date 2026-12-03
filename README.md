# Cumulative-row sign changes and half-BPS charge separation

Private research draft of an argument for Kemp’s Conjecture 1 on half-BPS charge separation. The English proof is in [paper/kemp-casimir-separation.pdf](paper/kemp-casimir-separation.pdf), with [editable TeX](paper/kemp-casimir-separation.tex). Independent proof, exact counterexample searches, source corrections, and Lean-supplier checks are retained in [evidence/research](evidence/research).

The owner requests native Lean workflow Steps 2–4. `deferCloseout` stops before Step 5. Consult `state.json`, compiler receipts, and the continuing coordinator audit for the actual formalization status; the English proof and finite testing are not substitutes for Lean verification.

The project-local launcher uses GPT-6.1 Sol/high and at most three concurrent worker processes, as requested. mathlib, physicslib, and the owner’s string-diagram Lean proofs are authorized for reuse. The current proof’s decisive step is a real-list sign-variation lemma; no indispensable use of the diagram calculus is claimed.

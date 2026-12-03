#!/usr/bin/env python3
"""Report a completed native Step 4 from current driver evidence; grant no credit."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent


def read_json(path):
    return json.loads((root / path).read_text())


def digest(path):
    return sha256((root / path).read_bytes()).hexdigest()


state = read_json("state.json")
graph = read_json("proof-graph.json")
items = state["plan"]["items"]
ids = {item["id"] for item in items}
assert ids <= state["proved"].keys(), "Native endpoint proofs remain"
assert graph["verified"] is True, "Continuing coordinator has not verified Step 4"
assert graph["inputHash"] == state["proofGraph"]["inputHash"]
assert graph["routingHash"] == state["proofGraph"]["routingHash"]
assert not graph["graph"]["holds"], "Native coordinator holds remain"
assert state["input"]["deferCloseout"] is True
assert state["complete"] is False, "Step 5 must remain deferred"

allowed = {"propext", "Classical.choice", "Quot.sound"}
records = []
for item in items:
    ident = item["id"]
    source = f"Proofs/{ident}.lean"
    receipt_path = f"evidence/{ident}-compile.json"
    receipt = read_json(receipt_path)
    assert receipt["ok"] and receipt["build"]["code"] == 0
    assert receipt["axioms"]["code"] == 0
    assert receipt["source_sha256"] == state["proved"][ident] == digest(source)
    artifact = f".lake/build/lib/lean/Proofs/{ident}.olean"
    assert receipt["olean_sha256"] == digest(artifact)
    output = receipt["axioms"]["output"]
    matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    if matches:
        axioms = {name.strip() for name in matches[-1].split(",") if name.strip()}
    else:
        assert "does not depend on any axioms" in output
        axioms = set()
    assert axioms <= allowed, (ident, axioms - allowed)
    records.append({"id": ident, "main": item["main"], "source": source,
                    "source_sha256": digest(source), "receipt": receipt_path,
                    "receipt_sha256": digest(receipt_path),
                    "olean_sha256": digest(artifact), "axioms": sorted(axioms)})

freeze = read_json("evidence/research/english-source-freeze.json")
assert digest("paper/kemp-casimir-separation.pdf") == freeze["pdf_sha256"]
assert digest("paper/kemp-casimir-separation.tex") == freeze["tex_sha256"]
summary = {
    "reported_at_utc": datetime.now(timezone.utc).isoformat(),
    "native_steps_2_to_4_complete": True,
    "step_5_deferred": True,
    "native_full_workflow_complete": False,
    "reviewed_translations": len(state["translations"]),
    "registered_endpoints": len(records),
    "continuing_coordinator_verified": True,
    "proof_graph_sha256": digest("proof-graph.json"),
    "state_sha256": digest("state.json"),
    "lean": state["input"]["lean"], "mathlib": state["input"]["mathlib"],
    "english_pdf_sha256": freeze["pdf_sha256"],
    "english_tex_sha256": freeze["tex_sha256"],
    "source_status_and_corrections": "paper/source-status-and-corrections.txt",
    "records": records,
}
(root / "verification-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
(root / "VERIFICATION.txt").write_text(
    "Kemp half-BPS charge separation — native Lean Steps 2–4\n\n"
    f"Reported at {summary['reported_at_utc']}\n"
    f"All {len(records)} planned endpoints are compiled and axiom checked. "
    "The continuing native coordinator has verified their actual compiled links.\n"
    "Step 2 coverage/planning and Step 3 independent endpoint reviews are complete. "
    "Step 4 proofs and compiled-link audit are complete. Step 5 was deliberately "
    "deferred at the owner's request; state.complete=false records that distinction.\n\n"
    "The four named English results are registered: variation contraction; "
    "real-list moment separation; first differing charge equals first differing "
    "shifted moment; and Kemp's charge-separation bound. The character theorem "
    "uses actual complex Specht class-sum traces, with a proved Frobenius formula. "
    "It assumes no abstract character–moment bridge.\n\n"
    "English paper: paper/kemp-casimir-separation.pdf (six pages). Its source "
    "and independent English audit remain at the frozen reviewed hashes. "
    "The source-freeze file's formalization status is historical, at freezing time.\n"
    "Machine-readable current proof, artifact and receipt hashes: verification-summary.json.\n"
    "Native dependency audit: proof-graph.json. External pins and actual uses: EXTERNAL_PROOFS.md.\n\n"
    "Allowed proof axioms are only propext, Classical.choice and Quot.sound. "
    "No sorry, admit or new axiom supplies a registered endpoint. Finite arithmetic "
    "is kernel checked. The 341967682 pair count and the bounded mathematical "
    "predicate are proved; historical execution of the separate Python experiments "
    "is retained as experimental evidence, not certified by a Lean execution theorem.\n\n"
    "Status and novelty: the exact target is Kemp, arXiv:2305.06768v2, "
    "Conjecture 1 (3.7), with the charge-index convention recorded in the paper. "
    "The author's July 2026 slides still mark it as a conjecture/future proof goal. "
    "The bounded source search found no later resolution; worldwide priority or "
    "an unpublished solution cannot be excluded by that search. This remains an "
    "AI-assisted private research draft.\n\n"
    "Relation to the owner's theory: Ian Xiao's Young-parabolic/string-diagram "
    "paper and Lean repository were assessed and cited as relevant infrastructure. "
    "No indispensable diagrammatic dependency is claimed. The decisive new "
    "argument is the real-list variation/moment theorem. mathlib and pinned "
    "TauCeti declarations are actual formal suppliers; physics-library screening "
    "and source-only owner declarations are not mislabeled as imported proofs.\n\n"
    "Source corrections and dismissed leads are fully recorded in "
    "paper/source-status-and-corrections.txt. Confirmed findings include Kemp's "
    "missing third-cycle constant (for (2,1), content-square sum 2 but actual "
    "T3=-1), the count/index terminology issue, and the SAIP slide-15 coefficient "
    "transcription. The incidental Weingarten normalization finding and dismissed "
    "sign-convention concern are retained with their exact sources and dispositions.\n"
)
print(f"Reported {len(records)} native endpoints and verified compiled links; Step 5 deferred.")

#!/usr/bin/env python3
"""
Local driver for testing any JSONL file inside CustomLibrary/
"""

from pathlib import Path
import sys

# Project root = directory that contains this script
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "python"))

from emp_library import EmpLibrary
from translator import Translator
from verifier_preparer import load_custom_definitions_jsonl, VerifierPreparer

def run_customs(jsonl_name: str, out_stem: str) -> None:
    empirics = ROOT / "CustomLibrary" / "custom_library.jsonl"
    customs  = ROOT / "CustomLibrary" / jsonl_name
    out_lean = ROOT / "EmpObligations" / f"{out_stem}_obligations.lean"
    out_json = ROOT / "EmpObligations" / f"{out_stem}_obligations.json"

    # Ensure output directory exists
    out_lean.parent.mkdir(parents=True, exist_ok=True)

    print(f"Loading empirical library: {empirics}")
    library = EmpLibrary()
    library.load_jsonl(empirics)

    translator = Translator(library)
    preparer   = VerifierPreparer()

    print(f"Loading custom definitions: {customs}")
    customs_list = load_custom_definitions_jsonl(customs)

    all_obs = []
    for custom in customs_list:
        print(f"\n=== {custom.name} ===")
        matches = translator.pattern_match(custom, top_k=8, min_score=1.5)
        print(f"  {len(matches)} candidate(s)")
        for i, m in enumerate(matches, 1):
            print(f"    {i}. score={m.score:.1f} → {m.emp.symbol} ({m.emp.id})")
            if m.reasons:
                print(f"       reasons: {', '.join(m.reasons)}")
        all_obs.extend(preparer.prepare(custom, matches, max_obligations=6))

    preparer.write_lean_file(all_obs, out_lean)
    out_json.write_text(preparer.render_json(all_obs, indent=2), encoding="utf-8")
    print(f"\nWrote {out_lean}")
    print(f"Wrote {out_json}")


if __name__ == "__main__":
    # Test the two shipped examples
    run_customs("custom_inverse_operator.jsonl", "inverse_operator")

    # run_customs("Dividing_by_1_and_3.jsonl", "dividing_by_1_and_3")

    # run_customs("equivalency_theorem.jsonl", "equivalency_theorem")

    # run_customs("staple_theorem.jsonl", "staple_theorem")

    # run_customs("selort.jsonl", "selort")

    # run_customs("denominator_tau,jsonl", "denominator_tau")

#!/usr/bin/env python3
"""
Driver: run custom definitions through Translator → VerifierPreparer
and write Lean obligations.
"""

from pathlib import Path
import sys

# Make the local python package importable
sys.path.insert(0, str(Path(__file__).resolve().parent / "python"))

from emp_library import EmpLibrary
from translator import Translator
from verifier_preparer import (
    load_custom_definitions_jsonl,
    VerifierPreparer,
)

def main():
    # ------------------------------------------------------------------
    # Paths (adjust only if your layout differs)
    # ------------------------------------------------------------------
    root = Path(__file__).resolve().parent
    empirics_path = root / "data" / "empirical_library.jsonl"
    customs_path  = root / "CustomLibrary" / "custom_inverse_operator.jsonl"
    out_lean      = root / "EmpObligations" / "generated_inverse_operator_obligations.lean"
    out_json      = root / "EmpObligations" / "generated_inverse_operator_obligations.json"

    # ------------------------------------------------------------------
    # 1. Load empirical library
    # ------------------------------------------------------------------
    library = EmpLibrary()
    library.load_jsonl(empirics_path)

    # ------------------------------------------------------------------
    # 2. Create a Translator
    # ------------------------------------------------------------------
    translator = Translator(library)

    # ------------------------------------------------------------------
    # 3. Load custom definitions
    # ------------------------------------------------------------------
    customs = load_custom_definitions_jsonl(customs_path)

    # ------------------------------------------------------------------
    # 4. For each custom definition:
    #      - call translator.pattern_match(custom)
    #      - feed matches into VerifierPreparer.prepare(...)
    # ------------------------------------------------------------------
    preparer = VerifierPreparer()
    all_obligations = []

    for custom in customs:
        print(f"\n=== Processing: {custom.name} ===")
        matches = translator.pattern_match(custom, top_k=8, min_score=1.5)

        print(f"  Found {len(matches)} candidate(s)")
        for i, m in enumerate(matches, 1):
            print(f"    {i}. score={m.score:.1f}  →  {m.emp.symbol} ({m.emp.id})")
            if m.reasons:
                print(f"       reasons: {', '.join(m.reasons)}")

        obligations = preparer.prepare(custom, matches, max_obligations=6)
        all_obligations.extend(obligations)

    # ------------------------------------------------------------------
    # 5. Write the resulting obligations
    # ------------------------------------------------------------------
    # Lean comment block
    preparer.write_lean_file(all_obligations, out_lean)

    # Optional: also write JSON for inspection
    out_json.write_text(
        preparer.render_json(all_obligations, indent=2),
        encoding="utf-8"
    )
    print(f"\n[Driver] Wrote JSON obligations → {out_json}")

    print("\nDone.")

if __name__ == "__main__":

    main()

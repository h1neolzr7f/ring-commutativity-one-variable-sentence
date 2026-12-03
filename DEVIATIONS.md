# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-499500`
- **Original Source**: [https://mathoverflow.net/questions/499500](https://mathoverflow.net/questions/499500) (MathOverflow unanswered (0 answers, 11 upvotes; posed by Noah Schweber in Aug 2025))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_499500.lean`](lean/OMAStatements/S_mo_499500.lean)
- **Statement Author**: `@AndrewG179` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_499500.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main)` (`disproof`)
- **Proof SHA-256**: `02408118e4f61f11d98fa286f40f281c0e12ad12a2963095851b17d40aa97a6d`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_499500.lean`)

```lean
theorem main :
    ∃ p : Sentence,
      ForcesCommutativity p ∧
        ∀ q : Sentence, ForcesCommutativity q → ImpliesInRings q p := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to the commutativity-forcing half (set A) of MathOverflow #499500; the dual question for set B is outside OMA.S_mo_499500.main and remains open.
- **Proof Technique Summary**: Constructs noncommutative prime-characteristic rings via free associative algebras F_p<a,b> with shortlex leading-term transcendence and 1-pebble bisimulation against Z/pZ.

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-499500.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_499500.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

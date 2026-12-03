# No Greatest One-Variable Sentence Forcing Commutativity in Unital Rings: A Formally Verified Disproof in Lean 4

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24772986.svg)](https://doi.org/10.5281/zenodo.24772986)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972)), `zorda` ([ORCID 0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 499500](https://mathoverflow.net/questions/499500) (posed by Noah Schweber on August 23, 2025; formalized in Lean 4 by `@AndrewG179` as `OMA.S_mo_499500.main` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_499500.lean`](lean/OMAStatements/S_mo_499500.lean) (third-party frozen statement by `@AndrewG179`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∃ p : Sentence,
      ForcesCommutativity p ∧
        ∀ q : Sentence, ForcesCommutativity q → ImpliesInRings q p := by
  sorry
```

## Main Result

We formally disprove `OMA.S_mo_499500.main` (`OMA.disproof`), showing that over the theory of unital rings in the language $\{+, \cdot, -, 0, 1\}$, the set $A$ of one-variable first-order sentences forcing commutativity has **no greatest (weakest) element** under semantic implication:

- **Jacobson-free commutativity-forcing family:** For every $m \in \mathbb{N}$, the one-variable sentence
  $$\psi_m \;:\equiv\; \forall x,\;\bigvee_{k=0}^{m-1} (x - k = 0) \qquad (\texttt{allNumeral m})$$
  forces commutativity in every unital ring (since integer multiples of $1$ commute) and holds in the prime field $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ for $m = p$.
- **Shortlex transcendence in $\mathbb{F}_p\langle a, b \rangle$:** For any prime $p$, in the noncommutative free associative algebra $R_p = \mathbb{F}_p\langle a, b \rangle = \texttt{MonoidAlgebra (ZMod p) (FreeMonoid Bool)}$, we prove directly from the two-sided monotonic shortlex total order on binary words that every non-scalar $x \in R_p \setminus \mathbb{F}_p$ is transcendental over $\mathbb{F}_p$: for every $0 \neq g \in \mathbb{F}_p[X]$ of degree $d$, the shortlex-leading word of $g(x)$ is $m^d$ with nonzero coefficient $g_d (x_m)^d$.
- **Quantitative 1-pebble back-and-forth transfer:** Given any one-variable sentence $\varphi$ with finite atomic polynomial set $P = \operatorname{polys}(\varphi)$ and degree sum $D = \sum_{f \in P} \deg(f)$, for every prime $p > D$ the prime field $\mathbb{F}_p$ contains a generic element $y_0$ avoiding all roots of nonzero reductions $\bar{f} \in \mathbb{F}_p[X]$ ($f \in P$). Matching scalars identically and mapping every non-scalar of $R_p$ to $y_0$ establishes a 1-pebble back-and-forth equivalence on $P$, transferring $\mathbb{F}_p \models \varphi$ to the noncommutative ring $\mathbb{F}_p\langle a, b \rangle \models \varphi$. Thus no commutativity-forcing sentence $\varphi \in A$ can hold in $\mathbb{F}_p$ for any prime $p > D(\varphi)$, refuting $\psi_p \models \varphi$.
- **Kernel Hygiene:** `lean/mo-499500.lean` ($549$ lines, $23{,}545$ bytes, $31$ theorems/lemmas, $9$ definitions/abbreviations, $1$ instance; SHA-256 `02408118e4f61f11d98fa286f40f281c0e12ad12a2963095851b17d40aa97a6d`), zero `sorry`, zero `axiom`, zero `native_decide`.

## Independent Reproduction (< 1 second)

```bash
# 1. Independently verify Lean hygiene, 3,150 shortlex monotonicity checks,
#    240 leading-monomial power checks, 288 transcendence evaluations across 8 primes,
#    36 prime-transfer tests across 12 sentences, and 5 tight p = D sharpness witnesses (~0.20s)
python3 scripts/01_verify_artifact.py lean/mo-499500.lean lean/OMAStatements/S_mo_499500.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_499500
lake env lean mo-499500.lean
```

## Scope & Methodology Disclosure

- **Statement Fidelity**: Exact match to the commutativity-forcing half (set A) of MathOverflow #499500; the dual question for set B is outside OMA.S_mo_499500.main and remains open.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_499500.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-499500.lean`, `lean/OMAStatements/S_mo_499500.lean` | Self-contained Lean 4.33.1 disproof & verbatim statement |
| `scripts/01_verify_artifact.py` | Independent stdlib-only Python verifier (0.20s) |
| `scripts/02_prior_art_audit.py` | Primary-source Zenodo / arXiv / OpenAlex / MathOverflow / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG previews |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness JSON reports |
| `DEVIATIONS.md` | Statement fidelity, scope, and methodology audit |
| `.github/workflows/lean-verify.yml` | Public GitHub Actions Lean 4.33.1 kernel + Python CI |

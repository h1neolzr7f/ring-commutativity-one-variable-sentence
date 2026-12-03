#!/usr/bin/env python3
"""Stage 1: Independent Stdlib-Only Verification for mo-499500 (OMA.disproof).

Performs four zero-shared-code audits against lean/mo-499500.lean and
lean/OMAStatements/S_mo_499500.lean:
  1. Static Lean 4 hygiene & declaration inventory (SHA-256, line/byte counts,
     zero forbidden tokens, exact OMA.disproof target signature).
  2. Shortlex order axioms on FreeMonoid Bool (all words of length <= 3:
     transitivity, totality, and two-sided concatenation monotonicity).
  3. Noncommutative algebra F_p<a, b> = MonoidAlgebra (ZMod p) (FreeMonoid Bool):
     noncommutativity (ab != ba), shortlex leading-monomial power theorem
     ((x^k)_{m^k} = (x_m)^k and (x^k)_w = 0 for w >_{sl} m^k), and
     transcendence of non-scalars over F_p across 8 primes p in {2..19}.
  4. One-variable first-order ring logic (L^1_R), numeral sentences allNumeral(m),
     Jacobson-type commutativity sentences, explicit generic elements y_0 in F_p,
     1-pebble back-and-forth transfer F_p <=> F_p<a, b> when p > sum deg(f),
     and boundary sharpness at p = sum deg(f).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sys
import time
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple


# ---------------------------------------------------------------------------
# 1. Static Lean Hygiene Audit
# ---------------------------------------------------------------------------

FORBIDDEN_TOKENS = [
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "implemented_by",
    "@[extern",
    "partial ",
    "trustCompiler",
    "Lean.ofReduceBool",
]


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def audit_static_hygiene(proof_path: str, stmt_path: str) -> dict:
    raw_proof = open(proof_path, "rb").read()
    raw_stmt = open(stmt_path, "rb").read()
    text_proof = raw_proof.decode("utf-8")
    text_stmt = raw_stmt.decode("utf-8")
    cleaned = strip_lean_comments(text_proof)

    forbidden_hits = {}
    for tok in FORBIDDEN_TOKENS:
        if tok.endswith(" ") or tok.startswith("@"):
            hits = cleaned.count(tok)
        else:
            hits = len(re.findall(rf"\b{re.escape(tok)}\b", cleaned))
        if hits > 0:
            forbidden_hits[tok] = hits

    thm_count = len(re.findall(r"(?m)^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+", cleaned))
    def_count = len(re.findall(r"(?m)^(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+", cleaned))
    inst_count = len(re.findall(r"(?m)^(?:private\s+|local\s+)?instance\b", cleaned))

    has_disproof_sig = bool(
        re.search(r"theorem\s+OMA\.disproof\s*:\s*¬\s*\(type_of%\s*@OMA\.S_mo_499500\.main\)", cleaned)
    )
    has_import_stmt = "import OMAStatements.S_mo_499500" in cleaned

    assert not forbidden_hits, f"Forbidden Lean tokens found: {forbidden_hits}"
    assert has_disproof_sig, "Missing exact OMA.disproof signature!"
    assert has_import_stmt, "Missing import OMAStatements.S_mo_499500!"

    return {
        "proof_lines": len(text_proof.splitlines()),
        "proof_bytes": len(raw_proof),
        "statement_lines": len(text_stmt.splitlines()),
        "statement_bytes": len(raw_stmt),
        "theorem_and_lemma_count": thm_count,
        "definition_and_abbrev_count": def_count,
        "instance_count": inst_count,
        "forbidden_token_hits": forbidden_hits,
        "has_exact_oma_disproof_signature": has_disproof_sig,
        "imports_statement_module": has_import_stmt,
    }


# ---------------------------------------------------------------------------
# 2. Shortlex Order on FreeMonoid Bool
# ---------------------------------------------------------------------------

Word = Tuple[int, ...]  # 0 = false ('a'), 1 = true ('b')


def lex_lt(u: Word, v: Word) -> bool:
    for a, b in zip(u, v):
        if a != b:
            return a < b
    return len(u) < len(v)


def sl_lt(u: Word, v: Word) -> bool:
    return (len(u) < len(v)) or (len(u) == len(v) and lex_lt(u, v))


def sl_le(u: Word, v: Word) -> bool:
    return u == v or sl_lt(u, v)


def sl_key(w: Word) -> Tuple[int, Word]:
    return (len(w), w)


def verify_shortlex_axioms(max_len: int = 3) -> dict:
    t0 = time.perf_counter()
    words: List[Word] = [()]
    for L in range(1, max_len + 1):
        for mask in range(1 << L):
            words.append(tuple((mask >> (L - 1 - i)) & 1 for i in range(L)))

    irrefl_checks = 0
    total_pairs = 0
    trans_triples = 0
    append_checks = 0

    for u in words:
        assert not sl_lt(u, u)
        irrefl_checks += 1

    for u in words:
        for v in words:
            total_pairs += 1
            lt_uv = sl_lt(u, v)
            lt_vu = sl_lt(v, u)
            assert (u == v) + lt_uv + lt_vu == 1
            if lt_uv:
                for w in words:
                    if sl_lt(v, w):
                        assert sl_lt(u, w)
                    trans_triples += 1
                    assert sl_lt(u + w, v + w)
                    assert sl_lt(w + u, w + v)
                    append_checks += 2

    # Check exact agreement with sl_key sorting
    sorted_words = sorted(words, key=sl_key)
    for i in range(len(sorted_words) - 1):
        assert sl_lt(sorted_words[i], sorted_words[i + 1])

    return {
        "max_word_length": max_len,
        "words_checked": len(words),
        "irreflexivity_checks": irrefl_checks,
        "trichotomy_pairs_checked": total_pairs,
        "transitivity_triples_checked": trans_triples,
        "two_sided_append_monotonicity_checks": append_checks,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# 3. Noncommutative Free Algebra F_p<a, b> & Transcendence Verification
# ---------------------------------------------------------------------------

class NCElement:
    """Element of F_p<a, b> = MonoidAlgebra (ZMod p) (FreeMonoid Bool)."""

    def __init__(self, p: int, coeffs: Dict[Word, int]):
        self.p = p
        self.coeffs: Dict[Word, int] = {w: c % p for w, c in coeffs.items() if c % p != 0}

    @staticmethod
    def scalar(p: int, c: int) -> "NCElement":
        return NCElement(p, {(): c % p})

    @staticmethod
    def gen_a(p: int) -> "NCElement":
        return NCElement(p, {(0,): 1})

    @staticmethod
    def gen_b(p: int) -> "NCElement":
        return NCElement(p, {(1,): 1})

    def is_zero(self) -> bool:
        return len(self.coeffs) == 0

    def is_scalar(self) -> bool:
        return all(w == () for w in self.coeffs)

    def coeff(self, w: Word) -> int:
        return self.coeffs.get(w, 0)

    def leading_word(self) -> Word:
        assert self.coeffs, "Zero element has no leading word"
        return max(self.coeffs.keys(), key=sl_key)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, NCElement) and self.p == other.p and self.coeffs == other.coeffs

    def __add__(self, other: "NCElement") -> "NCElement":
        assert self.p == other.p
        out = dict(self.coeffs)
        for w, c in other.coeffs.items():
            out[w] = (out.get(w, 0) + c) % self.p
        return NCElement(self.p, out)

    def scale(self, c: int) -> "NCElement":
        c %= self.p
        if c == 0:
            return NCElement(self.p, {})
        return NCElement(self.p, {w: (v * c) % self.p for w, v in self.coeffs.items()})

    def __mul__(self, other: "NCElement") -> "NCElement":
        assert self.p == other.p
        out: Dict[Word, int] = {}
        p = self.p
        for w1, c1 in self.coeffs.items():
            for w2, c2 in other.coeffs.items():
                w = w1 + w2
                out[w] = (out.get(w, 0) + c1 * c2) % p
        return NCElement(p, out)

    def __pow__(self, k: int) -> "NCElement":
        res = NCElement.scalar(self.p, 1)
        base = self
        n = k
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res


def eval_poly_nc(poly: List[int], x: NCElement) -> NCElement:
    """Evaluate integer polynomial sum_k poly[k] X^k at x in F_p<a, b>."""
    p = x.p
    acc = NCElement.scalar(p, 0)
    xk = NCElement.scalar(p, 1)
    for c in poly:
        cm = c % p
        if cm != 0:
            acc = acc + xk.scale(cm)
        xk = xk * x
    return acc


def eval_poly_zmod(poly: List[int], y: int, p: int) -> int:
    acc = 0
    yk = 1
    for c in poly:
        acc = (acc + c * yk) % p
        yk = (yk * y) % p
    return acc


def poly_deg_z(poly: List[int]) -> int:
    d = len(poly) - 1
    while d > 0 and poly[d] == 0:
        d -= 1
    return d


def poly_mod_p(poly: List[int], p: int) -> List[int]:
    out = [c % p for c in poly]
    while out and out[-1] == 0:
        out.pop()
    return out


def verify_nc_algebra_and_transcendence() -> dict:
    t0 = time.perf_counter()
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    noncomm_verified = 0
    power_checks = 0
    transcendence_checks = 0

    for p in primes:
        a = NCElement.gen_a(p)
        b = NCElement.gen_b(p)
        ab = a * b
        ba = b * a
        assert ab != ba
        assert ab.coeff((0, 1)) == 1 and ba.coeff((0, 1)) == 0
        noncomm_verified += 1

        # Rich test suite of non-scalar elements in F_p<a, b>
        samples = [
            a,
            b,
            a + b,
            (a * b) + NCElement.scalar(p, 1),
            a + b.scale(2 % p if p > 2 else 1) + (b * a),
            (a * a) + (a * b) + (b * b) + NCElement.scalar(p, p - 1),
        ]

        # Test leading-monomial power theorem for k = 0..4
        for x in samples:
            assert not x.is_scalar()
            m = x.leading_word()
            xm = x.coeff(m)
            assert len(m) > 0 and xm != 0
            for k in range(5):
                xk = x ** k
                mk = m * k
                assert xk.coeff(mk) == pow(xm, k, p)
                for w in xk.coeffs:
                    assert sl_le(w, mk)
                power_checks += 1

        # Test transcendence on nonzero polynomials g in F_p[X] of degrees 1..4
        test_polys = [
            [1, 1],                         # X + 1
            [p - 1, 0, 1],                  # X^2 - 1
            [0, p - 1, 1],                  # X^2 - X
            [1, 1, 0, 1],                   # X^3 + X + 1
            [p - 1, 2 % p, p - 1, 0, 1],    # X^4 - X^2 + 2X - 1
            [0, 1, 0, 1, p - 1],            # -X^4 + X^3 + X
        ]
        for x in samples:
            m = x.leading_word()
            xm = x.coeff(m)
            for g in test_polys:
                gm = poly_mod_p(g, p)
                assert gm, "Expected nonzero polynomial mod p"
                d = len(gm) - 1
                val = eval_poly_nc(g, x)
                assert not val.is_zero()
                md = m * d
                assert val.leading_word() == md
                assert val.coeff(md) == (gm[d] * pow(xm, d, p)) % p
                transcendence_checks += 1

    return {
        "primes_tested": primes,
        "noncommutativity_witnesses_verified": noncomm_verified,
        "leading_monomial_power_checks": power_checks,
        "transcendence_evaluations_verified": transcendence_checks,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


# ---------------------------------------------------------------------------
# 4. One-Variable Logic L^1_R, Numeral Sentences, Generic Elements & Transfer
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Falsum:
    pass


@dataclass(frozen=True)
class Vanishes:
    poly: Tuple[int, ...]


@dataclass(frozen=True)
class Implies:
    left: object
    right: object


@dataclass(frozen=True)
class ForallX:
    body: object


def neg(f: object) -> object:
    return Implies(f, Falsum())


def disj(f: object, g: object) -> object:
    return Implies(neg(f), g)


def conj(f: object, g: object) -> object:
    return neg(Implies(f, neg(g)))


def exists_x(body: object) -> object:
    return neg(ForallX(neg(body)))


def is_numeral_below(m: int) -> object:
    if m == 0:
        return Falsum()
    k = m - 1
    return Implies(Implies(Vanishes((-k, 1)), Falsum()), is_numeral_below(k))


def all_numeral(m: int) -> object:
    return ForallX(is_numeral_below(m))


def polys_of(phi: object) -> Set[Tuple[int, ...]]:
    if isinstance(phi, Falsum):
        return set()
    if isinstance(phi, Vanishes):
        return {phi.poly}
    if isinstance(phi, Implies):
        return polys_of(phi.left) | polys_of(phi.right)
    if isinstance(phi, ForallX):
        return polys_of(phi.body)
    raise TypeError(phi)


def degree_sum(phi: object) -> int:
    return sum(poly_deg_z(list(f)) for f in polys_of(phi))


def holds_zmod(phi: object, p: int, x: int = 0) -> bool:
    if isinstance(phi, Falsum):
        return False
    if isinstance(phi, Vanishes):
        return eval_poly_zmod(list(phi.poly), x, p) == 0
    if isinstance(phi, Implies):
        return (not holds_zmod(phi.left, p, x)) or holds_zmod(phi.right, p, x)
    if isinstance(phi, ForallX):
        return all(holds_zmod(phi.body, p, y) for y in range(p))
    raise TypeError(phi)


def holds_nc_exact(phi: object, p: int, x_type: int | None = 0) -> bool:
    """Exact truth value in F_p<a, b> using the complete classification of 1-types:
       - x_type = c in {0, ..., p-1} represents scalar emb(c);
       - x_type = None represents any non-scalar (transcendental over F_p),
         where f(x) = 0 iff f mod p == 0 in F_p[X].
    Because every non-scalar is transcendental over F_p (verified independently above),
    this computes the exact semantic truth value of any L^1_R formula in F_p<a, b>.
    """
    if isinstance(phi, Falsum):
        return False
    if isinstance(phi, Vanishes):
        if x_type is None:
            return len(poly_mod_p(list(phi.poly), p)) == 0
        return eval_poly_zmod(list(phi.poly), x_type, p) == 0
    if isinstance(phi, Implies):
        return (not holds_nc_exact(phi.left, p, x_type)) or holds_nc_exact(phi.right, p, x_type)
    if isinstance(phi, ForallX):
        all_types: List[int | None] = list(range(p)) + [None]
        return all(holds_nc_exact(phi.body, p, t) for t in all_types)
    raise TypeError(phi)


def holds_mat2_fp(phi: object, p: int, mat: Tuple[int, int, int, int] = (0, 0, 0, 0)) -> bool:
    """Exact evaluation in the noncommutative 2x2 matrix ring M_2(F_p)."""
    def mat_mul(A, B):
        return (
            (A[0] * B[0] + A[1] * B[2]) % p,
            (A[0] * B[1] + A[1] * B[3]) % p,
            (A[2] * B[0] + A[3] * B[2]) % p,
            (A[2] * B[1] + A[3] * B[3]) % p,
        )

    def eval_poly_mat(poly, A):
        acc = [0, 0, 0, 0]
        Ak = (1 % p, 0, 0, 1 % p)
        for c in poly:
            cm = c % p
            if cm:
                for i in range(4):
                    acc[i] = (acc[i] + cm * Ak[i]) % p
            Ak = mat_mul(Ak, A)
        return tuple(acc)

    if isinstance(phi, Falsum):
        return False
    if isinstance(phi, Vanishes):
        return eval_poly_mat(phi.poly, mat) == (0, 0, 0, 0)
    if isinstance(phi, Implies):
        return (not holds_mat2_fp(phi.left, p, mat)) or holds_mat2_fp(phi.right, p, mat)
    if isinstance(phi, ForallX):
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    for d in range(p):
                        if not holds_mat2_fp(phi.body, p, (a, b, c, d)):
                            return False
        return True
    raise TypeError(phi)


def find_generic_zmod(P: Set[Tuple[int, ...]], p: int) -> Tuple[int, Set[int]]:
    bad: Set[int] = set()
    for f in P:
        fp = poly_mod_p(list(f), p)
        if fp:
            for y in range(p):
                if eval_poly_zmod(list(f), y, p) == 0:
                    bad.add(y)
    D = sum(poly_deg_z(list(f)) for f in P)
    assert len(bad) <= D < p
    good = [y for y in range(p) if y not in bad]
    assert good
    y0 = good[0]
    for f in P:
        fp = poly_mod_p(list(f), p)
        assert (eval_poly_zmod(list(f), y0, p) == 0) == (len(fp) == 0)
    return y0, bad


def next_prime(n: int) -> int:
    def is_prime(k: int) -> bool:
        if k < 2:
            return False
        d = 2
        while d * d <= k:
            if k % d == 0:
                return False
            d += 1
        return True

    cand = max(2, n)
    while not is_prime(cand):
        cand += 1
    return cand


def verify_logic_and_transfer() -> dict:
    t0 = time.perf_counter()

    # A. Verify allNumeral(p) holds in F_p and fails in F_p<a, b> and M_2(F_p)
    numeral_rows = []
    for p in [2, 3, 5, 7, 11, 13, 17, 19]:
        psi = all_numeral(p)
        D = degree_sum(psi)
        assert D == p
        in_fp = holds_zmod(psi, p)
        in_nc = holds_nc_exact(psi, p)
        assert in_fp is True and in_nc is False
        in_m2 = holds_mat2_fp(psi, p) if p <= 3 else None
        if in_m2 is not None:
            assert in_m2 is False
        numeral_rows.append({
            "p": p,
            "degree_sum": D,
            "holds_in_Fp": in_fp,
            "holds_in_Fp_ab": in_nc,
            "holds_in_M2_Fp": in_m2,
        })

    # B. Benchmark suite of concrete one-variable sentences (both commutativity-forcing
    #    and non-commutativity-forcing, with nested quantifiers)
    sentences = [
        ("allNumeral(2)", all_numeral(2), True),
        ("allNumeral(3)", all_numeral(3), True),
        ("allNumeral(5)", all_numeral(5), True),
        ("allNumeral(7)", all_numeral(7), True),
        ("Jacobson Boolean: forall x, x^2 - x = 0", ForallX(Vanishes((0, -1, 1))), True),
        ("Jacobson Cubic: forall x, x^3 - x = 0", ForallX(Vanishes((0, -1, 0, 1))), True),
        ("Jacobson Quartic: forall x, x^4 - x = 0", ForallX(Vanishes((0, -1, 0, 0, 1))), True),
        ("Disjunction: Boolean v allNumeral(5)", disj(ForallX(Vanishes((0, -1, 1))), all_numeral(5)), True),
        ("Nested: (exists x, x^2 - 2 = 0) -> (forall x, x^3 - x = 0)",
         Implies(exists_x(Vanishes((-2, 0, 1))), ForallX(Vanishes((0, -1, 0, 1)))), False),
        ("Existential quadratic: exists x, x^2 + 1 = 0", exists_x(Vanishes((1, 0, 1))), False),
        ("Generic-true: exists x, (x^2 - x != 0) & (x^3 - 1 != 0)",
         exists_x(conj(neg(Vanishes((0, -1, 1))), neg(Vanishes((-1, 0, 0, 1))))), False),
        ("Constant char: (5 = 0) -> (exists x, x^2 - 2 != 0)",
         Implies(Vanishes((5,)), exists_x(neg(Vanishes((-2, 0, 1))))), False),
    ]

    transfer_rows = []
    transfer_checks = 0
    for name, phi, forces_comm in sentences:
        P = polys_of(phi)
        D = degree_sum(phi)
        p_star = next_prime(D + 1)
        # Test transfer across 3 consecutive primes > D
        tested_primes = []
        cand = p_star
        for _ in range(3):
            y0, bad = find_generic_zmod(P, cand)
            v_fp = holds_zmod(phi, cand)
            v_nc = holds_nc_exact(phi, cand)
            assert v_fp == v_nc, f"Transfer mismatch for {name} at p={cand}"
            if forces_comm:
                assert v_fp is False, f"Commutativity-forcing sentence held in F_{cand} for p={cand} > D={D}!"
            tested_primes.append({
                "p": cand,
                "bad_count": len(bad),
                "generic_y0": y0,
                "holds_in_Fp": v_fp,
                "holds_in_Fp_ab": v_nc,
            })
            transfer_checks += 1
            cand = next_prime(cand + 1)
        transfer_rows.append({
            "name": name,
            "num_polys": len(P),
            "degree_sum": D,
            "forces_commutativity": forces_comm,
            "first_prime_gt_D": p_star,
            "transfer_tests": tested_primes,
        })

    # C. Boundary sharpness check: at p = D, F_p and F_p<a, b> CAN diverge!
    sharpness_witnesses = [
        ("allNumeral(2)", all_numeral(2), 2),
        ("allNumeral(3)", all_numeral(3), 3),
        ("allNumeral(5)", all_numeral(5), 5),
        ("Jacobson Boolean (x^2 - x = 0)", ForallX(Vanishes((0, -1, 1))), 2),
        ("Jacobson Cubic (x^3 - x = 0)", ForallX(Vanishes((0, -1, 0, 1))), 3),
    ]
    sharp_results = []
    for name, phi, p in sharpness_witnesses:
        D = degree_sum(phi)
        assert D == p
        v_fp = holds_zmod(phi, p)
        v_nc = holds_nc_exact(phi, p)
        assert v_fp is True and v_nc is False
        sharp_results.append({
            "name": name,
            "p_eq_D": p,
            "holds_in_Fp": v_fp,
            "holds_in_Fp_ab": v_nc,
        })

    return {
        "numeral_sentences_verified": len(numeral_rows),
        "numeral_sentence_table": numeral_rows,
        "sentences_tested_for_transfer": len(sentences),
        "total_transfer_prime_checks": transfer_checks,
        "transfer_table": transfer_rows,
        "boundary_sharpness_witnesses": sharp_results,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }


def main():
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <statement.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    t_total = time.perf_counter()

    report = {
        "problem_id": "mo-499500",
        "proof_file": proof_path,
        "statement_file": stmt_path,
        "proof_sha256": sha256_file(proof_path),
        "statement_sha256": sha256_file(stmt_path),
        "static_hygiene": audit_static_hygiene(proof_path, stmt_path),
        "shortlex_verification": verify_shortlex_axioms(max_len=3),
        "nc_algebra_verification": verify_nc_algebra_and_transcendence(),
        "logic_transfer_verification": verify_logic_and_transfer(),
        "total_elapsed_sec": 0.0,
        "all_checks_passed": True,
    }
    report["total_elapsed_sec"] = round(time.perf_counter() - t_total, 4)

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({
        "problem_id": report["problem_id"],
        "proof_sha256": report["proof_sha256"],
        "statement_sha256": report["statement_sha256"],
        "static_hygiene": report["static_hygiene"],
        "shortlex_verification": report["shortlex_verification"],
        "nc_algebra_verification": report["nc_algebra_verification"],
        "logic_transfer_summary": {
            "numeral_sentences_verified": report["logic_transfer_verification"]["numeral_sentences_verified"],
            "sentences_tested_for_transfer": report["logic_transfer_verification"]["sentences_tested_for_transfer"],
            "total_transfer_prime_checks": report["logic_transfer_verification"]["total_transfer_prime_checks"],
            "boundary_sharpness_witnesses": len(report["logic_transfer_verification"]["boundary_sharpness_witnesses"]),
            "elapsed_sec": report["logic_transfer_verification"]["elapsed_sec"],
        },
        "total_elapsed_sec": report["total_elapsed_sec"],
        "all_checks_passed": report["all_checks_passed"],
    }, indent=2))


if __name__ == "__main__":
    main()

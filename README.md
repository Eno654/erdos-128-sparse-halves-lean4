# Erdős Problem #128 — Improved Unconditional Sparse Halves Bound (`261/10000 = 0.0261`) in Lean 4

[![CI](https://github.com/Eno654/erdos-128-sparse-halves-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/Eno654/erdos-128-sparse-halves-lean4/actions/workflows/ci.yml)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--11--26--000048-2563eb)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000048&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24562779.svg)](https://doi.org/10.5281/zenodo.24562779)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0005--7733--7079-A6CE39)](https://orcid.org/0009-0005-7733-7079)

Standalone, **zero-dependency** (no Mathlib required), **zero-`sorry`**, **zero-`native_decide`**, **zero-custom-axiom** Lean 4 (`v4.36.0`) formal proof of a new unconditional upper bound for [Erdős Problem #128](https://www.erdosproblems.com/128) (the *Sparse Halves Conjecture* for triangle-free graphs):

> **Theorem (`Erdos128.erdos_128_sparse_half_261_10000`).** Every finite simple triangle-free graph $G$ on $n$ vertices contains a vertex subset $S$ of exact size $\lfloor n/2 \rfloor$ spanning at most
> $$|E(G[S])| \le \frac{261}{10000}\,n^2 = 0.0261\,n^2$$
> undirected edges.

This strictly improves Alexander Razborov's unconditional upper bound of $\frac{27}{1024}\,n^2 \approx 0.0263671875\,n^2$ (*"More about sparse halves in triangle-free graphs"*, `arXiv:2104.09406`, Sbornik: Mathematics 213, 2022) — and achieves this sharper bound at **order $N = 7$** (only 107 non-isomorphic triangle-free graphs and **18 exact integer Cauchy–Schwarz squares**, rather than order $N = 8$ with 410 graphs) via a new family of symmetric non-edge union inequalities verified end-to-end inside the Lean 4 kernel.

**Registered & Archived:**
- **Palomar Registry:** [`PALOMAR-2026-11-26-000048 v1`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000048&version=1) (triple-kernel verified by `Lean 4`, `NanoDa`, and `con-ron`)
- **Zenodo Archive (Lean 4 proof + companion order-$8$ exact rational certificate):** DOI [`10.5281/zenodo.24562779`](https://doi.org/10.5281/zenodo.24562779) (Concept DOI [`10.5281/zenodo.24562778`](https://doi.org/10.5281/zenodo.24562778))
  - The companion Zenodo archive (`erdos-128-n8-exact-cert-16-625.zip`) further extends the same symmetric non-edge union family to order $N = 8$ (410 graphs, 9 Cauchy–Schwarz blocks, 529 rank-1 integer squares), proving **$|E(G[S])| \le \frac{16}{625}\,n^2 = 0.0256\,n^2 < \frac{1}{39}\,n^2$** in pure exact Python `fractions.Fraction` arithmetic (eliminating $12.05\%$ of the remaining gap from $\frac{27}{1024}$ to Erdős's conjectured $\frac{1}{50}$).

Author: **Cristian George Anuta** ([ORCID 0009-0005-7733-7079](https://orcid.org/0009-0005-7733-7079))  
*Developed using **Gemini 4 Neon** together with [**OXYO.si**](https://oxyo.si), an independent neuro-symbolic reasoning system developed by the author since March 22, 2026.*

This repository follows the [Palomar Registry](https://palomar-registry.org/) layout (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`) for independent multi-kernel verification (`Lean 4`, `NanoDa`, `con-ron`).

## Verified Theorem (`Challenge.lean` ↔ `Solution.lean`)

| Declaration | Mathematical Statement | Proof Technique | Axioms |
| :--- | :--- | :--- | :--- |
| `Erdos128.erdos_128_sparse_half_261_10000` | For every $n \in \mathbb{N}$ and every irreflexive, symmetric, triangle-free graph on `Fin n`, there exists $S \subseteq \mathrm{Fin}\,n$ with $\|S\| = \lfloor n/2 \rfloor$ and $10000 \cdot (\text{\# ordered edges in } S) \le 522\,n^2$ (i.e., $\|E(G[S])\| \le \frac{261}{10000}\,n^2$) | Pure-integer concavity rounding + symmetric non-edge union inequalities ($H_t$) + inductive 7-vertex triangle-free classification (107 canonical graphs) + $m$-fold blow-up Flag Algebras with an 18-square exact integer SOS certificate | `[propext, Quot.sound, Classical.choice]` |

## Proof Architecture (Zero Mathlib, Zero Floating Point)

The entire development avoids real analysis, graphons, measure theory, and floating-point arithmetic by working directly in exact integer arithmetic (`Nat` / `Int`) over finite graphs and their balanced $m$-fold blow-ups:

1. **`Erdos128/Basic.lean`** — Finite sums `sumFin` / `sumFinNat`, linearity, index swapping, delta sums, and bijection invariance (`sumFin_perm`).
2. **`Erdos128/Concavity.lean`** — Pure-integer **Concavity Rounding Theorem** (`half_quadForm_gt`): if every $\lfloor n/2 \rfloor$-subset spans strictly more than $\beta n^2$ edges, then every fractional half-measure $w : \mathrm{Fin}\,n \to \{0,\dots,D\}$ with $2\sum w = n D$ has strictly greater quadratic edge form $Q(w) > 2\beta n^2 D^2$ (works unconditionally for all $n \ge 1$, both even and odd).
3. **`Erdos128/PointwiseIneq.lean`** — Pure-integer proofs of the fractional-half pointwise inequalities on any counterexample: global density ($\rho > 8\beta$), edge neighborhood inequality ($R_1$), and the universal symmetric non-edge union AM–GM inequality ($H_t$ for arbitrary rational $t = t_n/t_d > 0$) with zero case splits.
4. **`Erdos128/Classification7.lean` & `Erdos128/Classification7Proof.lean`** — Inductive classification of all 107 non-isomorphic triangle-free graphs on `Fin 7` (`exists_iso_canon7`), verified via 1,318 canonical independent-set extensions inside the Lean kernel (`decide`, zero `native_decide`).
5. **`Erdos128/Certificate7Data.lean`, `Erdos128/CertCheck0..3.lean`, `Erdos128/Certificate7.lean`** — Compact exact-integer order-7 Flag Algebra certificate (4 Cauchy–Schwarz blocks, 18 rank-1 squares, 6 active pointwise inequalities) verified on all 107 canonical graphs with a strictly negative slack (`CERT_MARGIN_NAT = 5774391645344`) entirely by kernel `decide` (sharded across 4 parallel modules).
6. **`Erdos128/BlowupFlag.lean`, `Erdos128/BlowupSos.lean`, `Erdos128/Graph7Bridge.lean`** — With-replacement blow-up SOS positivity (`0 ≤ sumFin7 (K7 (blowupAdj hm adj))`), collision-error upper bound $O(M^6)$, permutation averaging over $S_7$, exact algebraic bridge to `evalCertG`, and asymptotic contradiction at blow-up factor $m = 10^{10}$.

## Repository Map

- `Challenge.lean` — Minimal, zero-custom-definition statement surface audited by human readers and `lake comparator`.
- `Solution.lean` — Exports `Erdos128.erdos_128_sparse_half_261_10000` matching `Challenge.lean` verbatim.
- `Erdos128/` — All self-contained proof modules (14 Lean files, zero external dependencies).
- `comparator.json` — Configuration for `lake comparator` (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — Machine-readable Palomar metadata (`v0.4` schema).
- `scripts/check-lean-sources.py` & `scripts/verify-comparator.sh` — Preflight source checks and Palomar Comparator runner.

## Quick Local Verification

With `elan` / Lean `v4.36.0` installed (no Mathlib download required):

```bash
python3 scripts/check-lean-sources.py
lake build
```

On Linux (or in GitHub Actions CI), run Palomar's full independent multi-kernel replay (`lake comparator` with `nanoda_bin` and `con-ron`):

```bash
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).

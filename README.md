# Constructive Rational Motzkin Transposition, `q`-Relaxed Multi-Sensor Polyhedral Threshold Certification, and Metric Consensus Dichotomies

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of constructive rational Motzkin transposition (Motzkin 1936) and necessary-and-sufficient rational dual certification of `q`-relaxed multi-sensor threshold estimation over finite unions of polyhedral cells ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139), Chapter 5).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`PolyhedralThresholdCert.rational_motzkin_transposition_iff`** *(formalizing Motzkin 1936)* — Constructive Fourier–Motzkin proof of `(¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S)` for arbitrary finite mixed weak/strict rational affine systems over `D → ℝ` and `D → ℚ` without compactness or boundedness.
2. **`PolyhedralThresholdCert.q_relaxed_polyhedral_multisensor_dual_certification`** — End-to-end multi-sensor polyhedral `q`-relaxed certification over cell unions `P : K → Finset (Row D)`, cellwise affine bounds `L, H : K → Row D`, and `M` affine sensors `h : Fin M → Row D` with noise bounds `ε i ≥ 0` and up to `q` outliers (where for a `q`-consistent state, `H ≤ τ - η` triggers the safe guarantee `CertSafe` and `L > τ + η` triggers the violation guarantee `CertViol`, while live measurements satisfying neither trigger can remain undecided): proves the exact `2q`-conflict sensor bridge (`(conflicts2eps h ε u v).card ≤ 2 * q`), unconditional `CertSafe`/`CertViol` disjointness, Motzkin checkability of `WF`, honest-subset characterization of `Live`, and `QRobustCertified ↔ DualCertificate` over explicit `(D ⊕ D)` paired systems `pairedSafeSys` and `pairedViolSys`.
3. **`PolyhedralThresholdCert.q_relaxed_reserve_impossibility_and_exact_conflict_budget`** — Proves unconditional persistent `q`-failure reserve decomposition at budget `q + 1`, conditional single-channel bilateral impossibility (under ordered bounds `L ≤ H` on `P`, nonempty `q`-reserve, nonempty `ScalarSafe` and `ScalarViol` subsets of `qRelax P s Θ (q + 1)`—where `ScalarViol` includes boundary equality `τ + η ≤ L x` at `η > 0`—and observation-tube coverage of `qRelax P s Θ (q + 1)`), and `Compatible U V (q - du) (q - dv) ↔ |conflicts U V| ≤ (q - du) + (q - dv)` under `du ≤ q`, `dv ≤ q`, and nonempty channel tubes (with `2q + 1 ≤ M` as the full-budget `(q, q)` corollary for disjoint Boolean singleton predictions on every channel).
4. **`PolyhedralThresholdCert.majority_metric_contraction_dichotomy_2delta_vs_delta`** — Proves the sharp `2δ` star diameter bound (`q < |G|`, attained on `tripleRelax`) versus strict `δ` contraction (`2q < |G|`) via pigeonhole channel overlap.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

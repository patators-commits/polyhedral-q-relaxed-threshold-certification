# Polyhedral & Noncompact Set-Membership Threshold Certification: Unconditional Rational Motzkin Completeness, `q`-Relaxed Reserve Obstructions, and Metric Consensus Dichotomies

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of guaranteed set-membership threshold certification (Milanese–Vicino 1991; Jaulin–Walter 1993) across disconnected, noncompact, and polyhedral-union state domains, including a complete constructive Fourier–Motzkin proof of the rational Motzkin transposition theorem (`¬ Feasible S ↔ DualCertificate S`) and necessary-and-sufficient dual certification of bilateral open-closed threshold predicates.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`PolyhedralThresholdCert.motzkin_transposition_and_polyhedral_threshold_iff`** — unconditional rational Motzkin transposition equivalence (`¬ Feasible S ↔ DualCertificate S`) over `ℝ^D` and necessary-and-sufficient rational dual certification of bilateral open-closed threshold predicates over finite unions of mixed polyhedral cells.
2. **`PolyhedralThresholdCert.general_domain_certification_ereal_and_topological_separation`** — `EReal` supremum equivalence paired with connected-vs-disconnected `Safe`/`Viol` separation pathologies, unbounded-diameter zero-sensor certification, and unattained open-boundary `IsLUB` certification.
3. **`PolyhedralThresholdCert.q_relaxed_reserve_impossibility_and_exact_conflict_budget`** — `q`-relaxed reserve decomposition, single-channel bilateral impossibility at budget `q + 1`, and exact residual conflict-budget solvability `Compatible U V (q - du) (q - dv) ↔ |conflicts U V| ≤ (q - du) + (q - dv)`.
4. **`PolyhedralThresholdCert.majority_metric_contraction_dichotomy_2delta_vs_delta`** — sharp `2δ` star-contraction bound under `q < |G|` (attained on `tripleRelax`) versus `δ` pairwise-overlap contraction under `2q < |G|`.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

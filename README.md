# Open-Closed Set-Membership Threshold Certification, $q$-Relaxed Reserve Impossibility, and $2q+1$ Majority Bounds

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of bilateral set-membership threshold certification across disconnected/unbounded domains, $q$-relaxed outlier-reserve impossibility, sharp $2q+1$ majority consensus bounds, and polyhedral Farkas dual certificates.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`PolyhedralThresholdCert.certified_iff_and_dead_band`** — exact `2ε` fiber-separation equivalence and dead-band obstruction.
2. **`PolyhedralThresholdCert.certified_iff_ereal_sup`** — extended-real (`EReal`) supremum characterization without compactness or attainment.
3. **`PolyhedralThresholdCert.reserve_blocks_bilateral_certification`** — nonempty `q`-failure reserve blocks single-channel bilateral certification at budget `q + 1`.
4. **`PolyhedralThresholdCert.majority_diameter_and_exact_2q_plus_1`** — metric diameter contraction under `2q + 1 ≤ |s|` and sharp `2q + 1 ≤ M` compatibility threshold.
5. **`PolyhedralThresholdCert.farkas_dual_certificate_soundness`** — nonnegative dual-multiplier soundness for mixed weak/strict affine inequalities.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `PolyhedralThresholdCert/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `PolyhedralThresholdCert/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `PolyhedralThresholdCert.lean` — top-level bridge connecting `PolyhedralThresholdCert/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

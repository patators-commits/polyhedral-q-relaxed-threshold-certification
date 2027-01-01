# Constructive Rational Motzkin Transposition, `q`-Relaxed Polyhedral Threshold and Minimax Diameter Certification, and Sharp Sensor-Augmentation Obstructions

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A5 (`polyhedral-q-relaxed-threshold-certification`) formalizes rational Motzkin transposition, guarded multi-sensor threshold certification, minimax diameter criteria, and sensor-augmentation obstructions in **Lean 4.37.1 + Mathlib v4.37.1**. The estimation framework adapts [Voskresenskii, Chapter 5](https://doi.org/10.5281/zenodo.25601139), with set-membership background from Milanese–Vicino (1991) and Jaulin–Walter (1993).

The project metadata reports `0 sorry`, `0 native_decide`, and standard axioms only for the proof implementation in `Solution.lean`. The supplied `Challenge.lean` is a statement interface containing `sorry` placeholders. `Solution.lean` and verification logs were not supplied for independent checking of the upgraded implementation; the preserved automation and review records are project provenance.

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

The following three names match `comparator.json`, in order. All have namespace `PolyhedralThresholdCert` and implementation module `Solution`.

1. **`PolyhedralThresholdCert.rational_motzkin_transposition_iff`** — For finite `D` and every finite mixed weak/strict rational affine system `S`, proves
   `(¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S)`.
   Dual multipliers are rational and nonnegative. No compactness or boundedness hypothesis is required. The project describes its proof method as variable-by-variable Fourier–Motzkin elimination.

2. **`PolyhedralThresholdCert.q_relaxed_polyhedral_multisensor_dual_certification`** — For finite `D`, arbitrary cell-index type `K`, rational affine cells, bounds and sensors, nonnegative rational noise radii, natural budget `q`, and rational `τ, η`, proves the common-measurement equivalence with at most `2q` sensor conflicts; guarded verdict disjointness; `WF ↔ ∀ k, DualCertificate (wfSystem P L H k)`; and `Live` iff some feasible state has a clean subset of cardinality `M - q`. It also characterizes `QRobustCertified` by certificates for every `wfSystem` and both `pairedSafeSys` and `pairedViolSys` for every cell pair and every `G` satisfying `M ≤ G.card + 2 * q`.

3. **`PolyhedralThresholdCert.q_relaxed_polyhedral_minimax_diameter_and_augmentation_obstruction`** — For finite `D` **and finite `K`**, with nonnegative baseline noise radii, proves the nine minimax, recession, and augmentation statements below.

Rows use `∑ i, aᵢxᵢ + b ≥ 0`, with strict positivity for strict rows. Cells may therefore contain strict inequalities. No general boundedness, closedness, or nonemptiness hypothesis is imposed.

`CertSafe` and `CertViol` include both `WF` and `Live`. For a feasible `q`-consistent state, `H ≤ τ - η` triggers the safe guarantee that every consistent feasible state has `H ≤ τ`; strict `τ + η < L` triggers the violation guarantee that every consistent feasible state has `τ < L`. Measurements for which neither trigger holds need not receive a verdict. The threshold declaration imposes no sign restriction on `η` and no assumption `q ≤ M`; `M - q` is truncated natural subtraction.

## Minimax Diameter and Augmentation

Write `L_k(x) = (L k).value x`, `H_k(x) = (H k).value x`, and

```text
C(u,v) = (conflicts2eps h ε u v).card.
```

A sensor is counted as a conflict precisely when its predictions differ by more than twice its noise radius. Call `G : Finset (Fin M)` admissible when `M ≤ G.card + 2 * q`.

`MinimaxBounded P L H h ε q Δ` means that some function `ẑ : (Fin M → ℝ) → ℝ` satisfies

```text
ẑ(y) - Δ ≤ L_k(x)    and    H_k(x) ≤ ẑ(y) + Δ
```

for every feasible state `(k, x)` and every measurement `y` that is `q`-consistent with `x`. The estimator is existential; no executable construction or regularity condition is specified.

The third theorem proves:

1. **Exact diameter criterion.** For every real `Δ`, the minimax bound is equivalent to
   `H_k(u) - L_j(v) ≤ 2 * Δ` for every ordered pair of feasible states with `C(u,v) ≤ 2 * q`. This equivalence assumes neither `WF` nor `Δ ≥ 0`.

2. **Rational dual certification.** For rational `Δ`, the minimax bound is equivalent to `DualCertificate (pairedDiamSys P L H h ε Δ k j G)` for every cell pair and admissible `G`. Each such system combines the two cells, agreement within `2ε` on `G`, and the strict diameter violation `H_k(u) - L_j(v) > 2 * Δ`.

3. **Threshold consequence.** Under `WF P L H`, a rational minimax bound `Δ` implies `QRobustCertified P L H h ε q τ η` for every rational `τ`, whenever rational `η` satisfies `2 * Δ ≤ η`.

4. **Point-target equivalence.** For rational `Δ`,
   `MinimaxBounded P H H h ε q Δ` is equivalent to `QRobustCertified P H H h ε q τ (2 * Δ)` for every rational `τ`.

5. **Existence of a finite bound.** Some real `Δ` satisfies the minimax bound exactly when the following holds: for every cell pair and admissible `G` with feasible `pairSys (P k) (P j) h ε G`, every pair of cell recession directions `d_u, d_v` satisfying
   `linVal (h i) d_u = linVal (h i) d_v` for all `i ∈ G` also satisfies
   `linVal (H k) d_u ≤ linVal (L j) d_v`.
   Here `InRecession S d` means `0 ≤ linVal r d` for every `r ∈ S`. The feasibility condition on `pairSys` is part of the criterion.

6. **Recession and lineality obstructions.** Suppose `x₀` fits cell `k`, `d` is a recession direction of that cell, `G` is admissible, and `linVal (h i) d = 0` for every `i ∈ G`. If `linVal (H k) d > 0` or `linVal (L k) d < 0`, every real minimax bound fails. If additionally `linVal r d = 0` for every cell row and either target slope is nonzero, `QRobustCertified` fails at every rational threshold and margin.

7. **Exact one-sensor decomposition.** Let `h₁, ε₁, y₁` describe one added sensor, and use `augVec` to concatenate sensor data and measurements. For every state and measurement,

   ```text
   Consistent_q (augVec h h₁) (augVec ε ε₁) (q + 1) x (augVec y y₁)
     ↔ Consistent_q h ε q x y
       ∨ (Consistent_q h ε (q + 1) x y ∧ clean h₁ ε₁ x y₁ 0).
   ```

   This clause requires neither cell feasibility nor nonnegativity of the added radius.

8. **Augmentation obstruction.** For natural `r, s` with `r ≤ 2 * s`, adding `r` sensors with nonnegative radii and increasing the budget to `q + s` preserves every baseline pair with at most `2 * q` conflicts as an augmented pair with at most `2 * (q + s)` conflicts. Consequently, every augmented minimax bound implies the baseline bound at the same real `Δ`, and every augmented threshold guarantee implies the baseline guarantee at the same rational `τ, η`.

9. **Sharp repeated-measurement example.** Let a rational affine functional `f` take different values at two feasible states, possibly in different cells. Set both target bounds to `f` and use `2 * q` baseline copies plus `r` added copies of `f`, all with zero noise radius. At budget `q + s`, `MinimaxBounded ... 0` holds **if and only if** `2 * s + 1 ≤ r`. This construction uses a baseline of exactly `2 * q` copies. Sufficiency of the sensor count is specific to these exact repeated measurements.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

`comparator.json` selects the three theorem names above, sets `Challenge` and `Solution` as the respective modules, lists no separate definition targets, and permits `propext`, `Quot.sound`, and `Classical.choice`.

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

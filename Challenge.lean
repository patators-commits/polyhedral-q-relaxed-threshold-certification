module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Constructive Rational Motzkin Transposition, `q`-Relaxed Polyhedral Threshold and Minimax Diameter Certification, and Sharp Sensor-Augmentation Obstructions

Statement interface for three declarations, with implementations designated in `Solution`
by `comparator.json`. The `sorry` placeholders in this interface are not proof implementations.

State coordinates `D` are finite. Each cell consists of finitely many rational affine
inequalities, allowing both weak and strict inequalities. The second declaration permits
an arbitrary cell-index type `K`; the third additionally assumes `[Fintype K]`.

1. `rational_motzkin_transposition_iff` (formalizing Motzkin 1936):
   for every `S : Finset (Row D)`,
   `(¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S)`.
   Dual multipliers are nonnegative rationals. No compactness or boundedness hypothesis
   is imposed. Rows use the convention `sum_i a_i x_i + b ≥ 0`, with strict positivity
   required for strict rows.

2. `q_relaxed_polyhedral_multisensor_dual_certification`:
   for indexed cells `P`, rational affine bounds `L, H`, rational affine sensors `h`,
   nonnegative rational noise radii `ε`, natural outlier budget `q`, and rational
   threshold and margin `τ, η`:
   * two states admit a common `q`-consistent measurement exactly when their number
     of sensor conflicts is at most `2 * q`;
   * `CertSafe` and `CertViol` are disjoint; both include `WF` and `Live` guards;
   * `WF P L H ↔ ∀ k, DualCertificate (wfSystem P L H k)`;
   * `Live` is equivalent to the existence of a feasible state and a clean sensor
     subset of cardinality `M - q`, using natural-number subtraction;
   * `QRobustCertified` is equivalent to certificates for every `wfSystem` and both
     `pairedSafeSys` and `pairedViolSys`, for every cell pair and every sensor subset
     `G` satisfying `M ≤ G.card + 2 * q`.

   For a feasible `q`-consistent state, `Safe` uses `H_k(x) ≤ τ - η` to trigger
   `CertSafe`, which requires `H ≤ τ` at every consistent feasible state.
   `Viol` uses the strict inequality `τ + η < L_k(x)` to trigger `CertViol`,
   which requires `τ < L` at every consistent feasible state.
   No verdict is required when neither trigger holds. No sign hypothesis on `η`
   or upper bound on `q` is imposed.

3. `q_relaxed_polyhedral_minimax_diameter_and_augmentation_obstruction`:
   assume finite `D` and `K`, rational affine data, and nonnegative baseline noise
   radii. Call `G` admissible when `M ≤ G.card + 2 * q`.

   `MinimaxBounded ... Δ` asserts the existence of a function
   `hat_z : (Fin M → ℝ) → ℝ` such that every feasible `q`-consistent state satisfies
   `hat_z y - Δ ≤ L_k(x)` and `H_k(x) ≤ hat_z y + Δ`.
   This is an existential assertion about a real-valued function.

   The declaration has nine conjuncts:
   (i) For every real `Δ`, `MinimaxBounded ... Δ ↔ PairedDiamBound ... Δ`.
       The latter requires `H_k(u) - L_j(v) ≤ 2 * Δ` for every ordered pair of
       feasible states having at most `2 * q` conflicts. Neither `WF` nor
       nonnegativity of `Δ` is assumed.
   (ii) For rational `Δ`, the minimax bound is equivalent to rational Motzkin
        certificates for `pairedDiamSys ... Δ k j G` for every cell pair and
        admissible `G`. These systems add the strict inequality
        `H_k(u) - L_j(v) > 2 * Δ` to `pairSys`.
   (iii) Under `WF`, rational `Δ, η` with `2 * Δ ≤ η`, and the minimax bound `Δ`,
         `QRobustCertified` holds at every rational threshold.
   (iv) For point targets `L = H`, and rational `Δ`, the minimax bound is equivalent
        to `QRobustCertified` at every rational threshold with margin `2 * Δ`.
   (v) Some real minimax bound exists exactly when, for every cell pair and
       admissible `G` whose `pairSys` is feasible, all cell recession directions
       `d_u, d_v` with equal sensor slopes on `G` satisfy
       `linVal (H k) d_u ≤ linVal (L j) d_v`.
       Here `InRecession S d` means `0 ≤ linVal r d` for every row `r ∈ S`.
   (vi) Suppose `x₀` fits cell `k`, `d` is a recession direction of that cell,
        `G` is admissible, and every sensor in `G` has zero slope along `d`.
        Positive upper-target slope or negative lower-target slope excludes
        every real minimax bound. If additionally every cell-row slope is zero
        and either target slope is nonzero, `QRobustCertified` fails for every
        rational threshold and margin.
   (vii) For one added sensor, consistency at budget `q + 1` is equivalent to
         baseline consistency at budget `q`, or baseline consistency at budget
         `q + 1` together with cleanliness of the added sensor. This identity
         holds for all states and measurements and imposes no sign condition
         on the added noise radius.
   (viii) For `r, s : ℕ`, adding `r ≤ 2 * s` sensors with nonnegative noise radii
          while increasing the budget to `q + s` preserves every baseline
          conflict pair. Every augmented minimax bound implies the baseline
          bound at the same real `Δ`; every augmented `QRobustCertified`
          guarantee implies the baseline guarantee at the same rational `τ, η`.
   (ix) Let a rational affine functional `f` take distinct values at two feasible
        states. With point target `f`, `2 * q` baseline copies and `r` added copies
        of `f`, all noise radii zero, and budget `q + s`, the zero-error minimax
        bound holds exactly when `2 * s + 1 ≤ r`.

The threshold-estimation framework adapts Chapter 5 of
`doi:10.5281/zenodo.25601139`, with set-membership background from
Milanese–Vicino (1991) and Jaulin–Walter (1993).
-/

namespace PolyhedralThresholdCert

open Finset
open scoped BigOperators Classical

noncomputable section

def OK {F : Type} [Zero F] [LE F] [LT F] (p : Prop) (z : F) : Prop :=
  0 ≤ z ∧ (p → 0 < z)

structure Row (D : Type) where
  a : D → ℚ
  b : ℚ
  strict : Bool

section PolyhedralDefs
variable {D : Type} [Fintype D]

def Row.value (r : Row D) (x : D → ℝ) : ℝ := (∑ i, (r.a i : ℝ) * x i) + r.b
def Row.holds (r : Row D) (x : D → ℝ) : Prop := OK (r.strict = true) (r.value x)
def Fits (S : Finset (Row D)) (x : D → ℝ) : Prop := ∀ r ∈ S, r.holds x
def Feasible (S : Finset (Row D)) : Prop := ∃ x, Fits S x
def FeasibleQ (S : Finset (Row D)) : Prop :=
  ∃ x : D → ℚ, ∀ r ∈ S, OK (r.strict = true) ((∑ i, r.a i * x i) + r.b)
abbrev Weight (D : Type) := Row D → ℚ
def A (S : Finset (Row D)) (w : Weight D) (i : D) : ℚ := ∑ r ∈ S, w r * r.a i
def B (S : Finset (Row D)) (w : Weight D) : ℚ := ∑ r ∈ S, w r * r.b
def Used (S : Finset (Row D)) (w : Weight D) : Prop := ∃ r ∈ S, r.strict = true ∧ 0 < w r
def DualCertificate (S : Finset (Row D)) : Prop :=
  ∃ w : Weight D, (∀ r ∈ S, 0 ≤ w r) ∧
    (∀ i, A S w i = 0) ∧ (B S w < 0 ∨ (B S w ≤ 0 ∧ Used S w))

def miss {I : Type} (s : Finset I) (p : I → Prop) : Finset I := s.filter fun i => ¬ p i

variable {M : ℕ}

def clean (h : Fin M → Row D) (ε : Fin M → ℚ) (x : D → ℝ) (y : Fin M → ℝ) (i : Fin M) : Prop :=
  |y i - (h i).value x| ≤ (ε i : ℝ)
def Consistent_q (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (x : D → ℝ) (y : Fin M → ℝ) : Prop :=
  (miss univ (clean h ε x y)).card ≤ q
def agrees (h : Fin M → Row D) (ε : Fin M → ℚ) (u v : D → ℝ) (i : Fin M) : Prop :=
  |(h i).value u - (h i).value v| ≤ 2 * (ε i : ℝ)
def conflicts2eps (h : Fin M → Row D) (ε : Fin M → ℚ) (u v : D → ℝ) : Finset (Fin M) :=
  miss univ (agrees h ε u v)

def upper (c : ℚ) (r : Row D) : Row D := ⟨fun i => -r.a i, c - r.b, false⟩
def lower (c : ℚ) (r : Row D) : Row D := ⟨r.a, r.b - c, true⟩
def gap (L H : Row D) : Row D := ⟨fun i => L.a i - H.a i, L.b - H.b, true⟩

def liftL (r : Row D) : Row (D ⊕ D) := ⟨Sum.elim r.a 0, r.b, r.strict⟩
def liftR (r : Row D) : Row (D ⊕ D) := ⟨Sum.elim 0 r.a, r.b, r.strict⟩
def agreeHi (r : Row D) (c : ℚ) : Row (D ⊕ D) := ⟨Sum.elim (fun i => -r.a i) r.a, c, false⟩
def agreeLo (r : Row D) (c : ℚ) : Row (D ⊕ D) := ⟨Sum.elim r.a (fun i => -r.a i), c, false⟩

def pairSys (U V : Finset (Row D)) (h : Fin M → Row D) (ε : Fin M → ℚ)
    (G : Finset (Fin M)) : Finset (Row (D ⊕ D)) :=
  U.image liftL ∪ V.image liftR ∪
    G.biUnion fun i => {agreeHi (h i) (2 * ε i), agreeLo (h i) (2 * ε i)}

variable {K : Type}

def WF (P : K → Finset (Row D)) (L H : K → Row D) : Prop :=
  ∀ (k : K) (x : D → ℝ), Fits (P k) x → (L k).value x ≤ (H k).value x
abbrev wfSystem (P : K → Finset (Row D)) (L H : K → Row D) (k : K) : Finset (Row D) :=
  insert (gap (L k) (H k)) (P k)
def Live (P : K → Finset (Row D)) (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (y : Fin M → ℝ) : Prop :=
  ∃ (k : K) (x : D → ℝ), Fits (P k) x ∧ Consistent_q h ε q x y
def CertSafe (P : K → Finset (Row D)) (L H : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (q : ℕ) (τ : ℚ) (y : Fin M → ℝ) : Prop :=
  WF P L H ∧ Live P h ε q y ∧ ∀ (j : K) (v : D → ℝ), Fits (P j) v →
    Consistent_q h ε q v y → (H j).value v ≤ (τ : ℝ)
def CertViol (P : K → Finset (Row D)) (L H : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (q : ℕ) (τ : ℚ) (y : Fin M → ℝ) : Prop :=
  WF P L H ∧ Live P h ε q y ∧ ∀ (j : K) (v : D → ℝ), Fits (P j) v →
    Consistent_q h ε q v y → (τ : ℝ) < (L j).value v
def Safe (P : K → Finset (Row D)) (H : K → Row D) (τ η : ℚ) (k : K) (x : D → ℝ) : Prop :=
  Fits (P k) x ∧ (H k).value x ≤ ((τ - η : ℚ) : ℝ)
def Viol (P : K → Finset (Row D)) (L : K → Row D) (τ η : ℚ) (k : K) (x : D → ℝ) : Prop :=
  Fits (P k) x ∧ ((τ + η : ℚ) : ℝ) < (L k).value x
def QRobustCertified (P : K → Finset (Row D)) (L H : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (q : ℕ) (τ η : ℚ) : Prop :=
  WF P L H ∧ ∀ (k : K) (x : D → ℝ) (y : Fin M → ℝ), Consistent_q h ε q x y →
    (Safe P H τ η k x → CertSafe P L H h ε q τ y) ∧
    (Viol P L τ η k x → CertViol P L H h ε q τ y)
abbrev pairedSafeSys (P : K → Finset (Row D)) (H : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (τ η : ℚ) (k j : K) (G : Finset (Fin M)) : Finset (Row (D ⊕ D)) :=
  pairSys (insert (upper (τ - η) (H k)) (P k)) (insert (lower τ (H j)) (P j)) h ε G
abbrev pairedViolSys (P : K → Finset (Row D)) (L : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (τ η : ℚ) (k j : K) (G : Finset (Fin M)) : Finset (Row (D ⊕ D)) :=
  pairSys (insert (lower (τ + η) (L k)) (P k)) (insert (upper τ (L j)) (P j)) h ε G

end PolyhedralDefs


def MinimaxBounded {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (Δ : ℝ) : Prop :=
  ∃ hat_z : (Fin M → ℝ) → ℝ, ∀ (k : K) (x : D → ℝ) (y : Fin M → ℝ),
    Fits (P k) x → Consistent_q h ε q x y →
      hat_z y - Δ ≤ (L k).value x ∧ (H k).value x ≤ hat_z y + Δ

def PairedDiamBound {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (Δ : ℝ) : Prop :=
  ∀ (k j : K) (u v : D → ℝ), Fits (P k) u → Fits (P j) v →
    (conflicts2eps h ε u v).card ≤ 2 * q →
      (H k).value u - (L j).value v ≤ 2 * Δ

def pairDiffGt {D : Type} (H L : Row D) (c : ℚ) : Row (D ⊕ D) :=
  ⟨Sum.elim H.a (fun i => -L.a i), H.b - L.b - c, true⟩

abbrev pairedDiamSys {D K : Type} {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (Δ : ℚ)
    (k j : K) (G : Finset (Fin M)) : Finset (Row (D ⊕ D)) :=
  insert (pairDiffGt (H k) (L j) (2 * Δ)) (pairSys (P k) (P j) h ε G)

def linVal {D : Type} [Fintype D] (r : Row D) (d : D → ℝ) : ℝ :=
  ∑ i, (r.a i : ℝ) * d i

def InRecession {D : Type} [Fintype D] (S : Finset (Row D)) (d : D → ℝ) : Prop :=
  ∀ r ∈ S, 0 ≤ linVal r d

def augVec {α : Type*} {M r : ℕ}
    (a : Fin M → α) (b : Fin r → α) (i : Fin (M + r)) : α :=
  if hi : i.val < M then a ⟨i.val, hi⟩
  else b ⟨i.val - M, by have := i.isLt; omega⟩
end

/-- **Unconditional Rational Motzkin Transposition & Rational-Real Feasibility Equivalence**
(formalizing Motzkin 1936): for every finite mixed weak/strict rational affine system
`S : Finset (Row D)` over `D → ℝ` (`[Fintype D]`, without compactness or boundedness),
infeasibility over `ℝ^D` holds **if and only if** `S` admits a nonnegative rational Motzkin dual
certificate `DualCertificate S`, and real feasibility `Feasible S` is equivalent to rational
feasibility `FeasibleQ S`. -/
theorem rational_motzkin_transposition_iff {D : Type} [Fintype D] (S : Finset (Row D)) :
    (¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S) := by
  sorry

/-- **End-to-End `q`-Relaxed Multi-Sensor Polyhedral Dual Threshold Certification**:
across any finite union of rational polyhedral cells `P : K → Finset (Row D)` (`[Fintype D]`),
cellwise rational affine bounds `L H : K → Row D`, `M` rational affine sensors `h : Fin M → Row D`
with noise radii `ε : Fin M → ℚ` (`∀ i, 0 ≤ ε i`), outlier budget `q : ℕ`, threshold `τ : ℚ`,
and margin `η : ℚ` (where for a `q`-consistent state `(k, x)`, `QRobustCertified` triggers the safe
guarantee `CertSafe` when `Safe` holds, `(H k).value x ≤ τ - η`, and triggers the violation
guarantee `CertViol` when `Viol` holds, `τ + η < (L k).value x`; live measurements whose consistent
states satisfy neither trigger can remain undecided):
(1) two states `u, v : D → ℝ` admit a common `q`-consistent measurement `y : Fin M → ℝ`
**if and only if** `(conflicts2eps h ε u v).card ≤ 2 * q`;
(2) guarded public certificates `CertSafe` and `CertViol` are unconditionally disjoint at every `y`,
model well-formedness satisfies `WF P L H ↔ ∀ k, DualCertificate (wfSystem P L H k)`, and measurement
consistency `Live` reduces to honest-channel subsets of cardinality `M - q`; and
(3) bilateral `q`-robust polyhedral certification `QRobustCertified P L H h ε q τ η` holds
**if and only if** `DualCertificate` holds on `wfSystem P L H k` for every `k` and on both explicit
`(D ⊕ D)` paired systems `pairedSafeSys` and `pairedViolSys` for all `(k, j)` and agreement sets
`G : Finset (Fin M)` with `M ≤ G.card + 2 * q`. -/
theorem q_relaxed_polyhedral_multisensor_dual_certification
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (τ η : ℚ)
    (hε : ∀ i, 0 ≤ ε i) :
    (∀ u v : D → ℝ,
      (∃ y, Consistent_q h ε q u y ∧ Consistent_q h ε q v y) ↔
        (conflicts2eps h ε u v).card ≤ 2 * q) ∧
    (∀ y : Fin M → ℝ, ¬ (CertSafe P L H h ε q τ y ∧ CertViol P L H h ε q τ y)) ∧
    (WF P L H ↔ ∀ k, DualCertificate (wfSystem P L H k)) ∧
    (∀ y : Fin M → ℝ,
      Live P h ε q y ↔ ∃ (k : K) (x : D → ℝ) (G : Finset (Fin M)),
        G.card = M - q ∧ Fits (P k) x ∧ ∀ i ∈ G, clean h ε x y i) ∧
    (QRobustCertified P L H h ε q τ η ↔
      (∀ k, DualCertificate (wfSystem P L H k)) ∧
      (∀ k j (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        DualCertificate (pairedSafeSys P H h ε τ η k j G)) ∧
      (∀ k j (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        DualCertificate (pairedViolSys P L h ε τ η k j G))) := by
  sorry

/-- **Minimax Diameter Certification and Sharp Sensor-Augmentation Obstructions.**

For finite unions of rational polyhedral cells, affine lower and upper target bounds,
nonnegative sensor noise radii, and an outlier budget `q`:

1. A simultaneous minimax half-width `Δ` exists precisely when every pair of feasible
   states with at most `2 * q` sensor conflicts has cross-diameter at most `2 * Δ`.
   This equivalence permits arbitrary real `Δ` and does not assume well-formedness.
2. For rational `Δ`, this minimax bound is equivalent to rational Motzkin certificates
   for all explicit paired diameter systems indexed by cell pairs and agreement subsets.
3. Under `WF P L H`, a minimax bound `Δ` guarantees bilateral threshold certification
   at every rational threshold whenever `2 * Δ ≤ η`.
4. For point functionals (`L = H`), uniform threshold certification with margin
   `2 * Δ` is equivalent to the minimax bound.
5. A finite minimax bound exists precisely when every feasible paired system has
   nonpositive objective slope along all paired recession directions agreeing on its
   designated sensor subset.
6. An unobservable recession ray with positive upper-target slope or negative
   lower-target slope prevents every finite minimax bound. An unobservable lineality
   direction changing either target prevents certification at every threshold and margin.
7. Adding one sensor while increasing the outlier budget to `q + 1` gives the exact
   decomposition into the baseline `q`-reserve and the clean-channel portion of the
   baseline `(q + 1)`-reserve.
8. Adding `r ≤ 2 * s` sensors while increasing the budget to `q + s` preserves all
   baseline conflict pairs. Consequently, any augmented minimax bound or threshold
   certification already holds for the baseline model.
9. For exact repeated measurements of an affine functional separating two feasible
   states, augmenting `2 * q` baseline copies by `r` copies at budget `q + s` permits
   zero-error minimax recovery precisely when `2 * s + 1 ≤ r`. -/
theorem q_relaxed_polyhedral_minimax_diameter_and_augmentation_obstruction
    {D K : Type} [Fintype D] [Fintype K] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) :
    (∀ Δ : ℝ, MinimaxBounded P L H h ε q Δ ↔ PairedDiamBound P L H h ε q Δ) ∧
    (∀ Δ : ℚ,
      MinimaxBounded P L H h ε q (Δ : ℝ) ↔
        ∀ (k j : K) (G : Finset (Fin M)), M ≤ G.card + 2 * q →
          DualCertificate (pairedDiamSys P L H h ε Δ k j G)) ∧
    (WF P L H → ∀ (Δ η : ℚ), 2 * Δ ≤ η →
      MinimaxBounded P L H h ε q (Δ : ℝ) →
        ∀ τ : ℚ, QRobustCertified P L H h ε q τ η) ∧
    (∀ Δ : ℚ,
      MinimaxBounded P H H h ε q (Δ : ℝ) ↔
        ∀ τ : ℚ, QRobustCertified P H H h ε q τ (2 * Δ)) ∧
    ((∃ Δ : ℝ, MinimaxBounded P L H h ε q Δ) ↔
      ∀ (k j : K) (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        Feasible (pairSys (P k) (P j) h ε G) →
        ∀ (d_u d_v : D → ℝ), InRecession (P k) d_u → InRecession (P j) d_v →
          (∀ i ∈ G, linVal (h i) d_u = linVal (h i) d_v) →
          linVal (H k) d_u ≤ linVal (L j) d_v) ∧
    (∀ (k : K) (x₀ d : D → ℝ) (G : Finset (Fin M)),
      Fits (P k) x₀ → InRecession (P k) d → M ≤ G.card + 2 * q →
      (∀ i ∈ G, linVal (h i) d = 0) →
      ((0 < linVal (H k) d ∨ linVal (L k) d < 0) →
        ∀ Δ : ℝ, ¬ MinimaxBounded P L H h ε q Δ) ∧
      ((∀ r ∈ P k, linVal r d = 0) →
        (linVal (H k) d ≠ 0 ∨ linVal (L k) d ≠ 0) →
        ∀ τ η : ℚ, ¬ QRobustCertified P L H h ε q τ η)) ∧
    (∀ (h₁ : Fin 1 → Row D) (ε₁ : Fin 1 → ℚ)
      (x : D → ℝ) (y : Fin M → ℝ) (y₁ : Fin 1 → ℝ),
      Consistent_q (augVec h h₁) (augVec ε ε₁) (q + 1) x (augVec y y₁) ↔
        Consistent_q h ε q x y ∨
          (Consistent_q h ε (q + 1) x y ∧ clean h₁ ε₁ x y₁ (0 : Fin 1))) ∧
    (∀ (r s : ℕ) (h_new : Fin r → Row D) (ε_new : Fin r → ℚ),
      r ≤ 2 * s → (∀ i, 0 ≤ ε_new i) →
      (∀ u v : D → ℝ, (conflicts2eps h ε u v).card ≤ 2 * q →
        (conflicts2eps (augVec h h_new) (augVec ε ε_new) u v).card ≤ 2 * (q + s)) ∧
      (∀ Δ : ℝ,
        MinimaxBounded P L H (augVec h h_new) (augVec ε ε_new) (q + s) Δ →
          MinimaxBounded P L H h ε q Δ) ∧
      (∀ τ η : ℚ,
        QRobustCertified P L H (augVec h h_new) (augVec ε ε_new) (q + s) τ η →
          QRobustCertified P L H h ε q τ η)) ∧
    (∀ (f : Row D) (s r : ℕ),
      (∃ (k j : K) (u v : D → ℝ),
        Fits (P k) u ∧ Fits (P j) v ∧ f.value u ≠ f.value v) →
      (MinimaxBounded P (fun _ => f) (fun _ => f)
        (augVec (fun _ : Fin (2 * q) => f) (fun _ : Fin r => f))
        (augVec (fun _ : Fin (2 * q) => (0 : ℚ)) (fun _ : Fin r => (0 : ℚ)))
        (q + s) 0 ↔ 2 * s + 1 ≤ r)) := by
  sorry

end PolyhedralThresholdCert

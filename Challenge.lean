module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Polyhedral & Noncompact Set-Membership Threshold Certification: Unconditional Rational Motzkin Completeness, `q`-Relaxed Reserve Obstructions, and Metric Consensus Dichotomies

Standalone statement surface formalizing guaranteed set-membership threshold certification
(Milanese–Vicino 1991; Jaulin–Walter 1993) across disconnected, noncompact, and polyhedral-union
state domains: unconditional rational Motzkin transposition equivalence (`¬ Feasible S ↔
DualCertificate S`) and necessary-and-sufficient dual certification of bilateral open-closed
threshold predicates, extended-real (`EReal`) extremal characterizations with topological
connectedness/attainment separations, `q`-relaxed reserve impossibility and exact combinatorial
conflict-budget solvability, and the `2δ` vs. `δ` metric contraction dichotomy.
-/

namespace PolyhedralThresholdCert

open scoped BigOperators Classical

def Fiber {E : Type*} (Ω : Set E) (h : E → ℝ) (ε y : ℝ) : Set E := {x ∈ Ω | |y - h x| ≤ ε}
def Safe {E : Type*} (Ω : Set E) (H : E → ℝ) (τ η : ℝ) : Set E := {x ∈ Ω | H x ≤ τ - η}
def Viol {E : Type*} (Ω : Set E) (L : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | (0 < η ∧ τ + η ≤ L x) ∨ (η = 0 ∧ τ < L x)}

def Certified {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) : Prop :=
  (∀ v ∈ Safe Ω H τ η, ∀ y, |y - h v| ≤ ε → ∀ u ∈ Fiber Ω h ε y, H u ≤ τ) ∧
  (∀ u ∈ Viol Ω L τ η, ∀ y, |y - h u| ≤ ε → ∀ v ∈ Fiber Ω h ε y, τ < L v)

def Avals {E : Type*} (Ω : Set E) (H h : E → ℝ) (τ η ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Safe Ω H τ η, |h u - h v| ≤ 2 * ε ∧ H u = z}

def Bvals {E : Type*} (Ω : Set E) (L h : E → ℝ) (τ ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Ω, |h u - h v| ≤ 2 * ε ∧ L v ≤ τ ∧ L u = z}

noncomputable def esup (S : Set ℝ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' S)
def CriticalAttainment (S : Set ℝ) (t : ℝ) : Prop := esup S = (t : EReal) → t ∈ S

def intervalModel : Set ℝ := Set.Icc 0 10
def gapModel : Set ℝ := Set.Icc 0 6 ∪ Set.Icc 8 10
def branchModel (R : ℝ) : Set ℝ := Set.Icc (-R) (-R + 10) ∪ Set.Icc (-20) (-10)
def openModel : Set ℝ := Set.Ico (-2) 1 ∪ {3}

noncomputable def failures {E I : Type*} (s : Finset I) (Θ : I → Set E) (x : E) : Finset I :=
  s.filter fun i => x ∉ Θ i

def qRelax {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) : Set E :=
  {x ∈ P | (failures s Θ x).card ≤ q}

def updated {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) (T : Set E) : Set E :=
  {x ∈ P | (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ q}

def triple (A B C : Set ℝ) : ℕ → Set ℝ :=
  fun i => if i = 0 then A else if i = 1 then B else C

def tripleRelax (A B C : Set ℝ) : Set ℝ :=
  qRelax Set.univ ({0, 1, 2} : Finset ℕ) (triple A B C) 1

noncomputable def conflicts {I Y : Type*} [Fintype I] (U V : I → Set Y) : Finset I :=
  Finset.univ.filter fun i => ¬ ∃ z, z ∈ U i ∧ z ∈ V i

noncomputable def rejected {I Y : Type*} [Fintype I] (U : I → Set Y) (y : I → Y) : Finset I :=
  Finset.univ.filter fun i => y i ∉ U i

def Compatible {I Y : Type*} [Fintype I] (U V : I → Set Y) (r t : ℕ) : Prop :=
  ∃ y : I → Y, (rejected U y).card ≤ r ∧ (rejected V y).card ≤ t

structure Row (D : Type*) where
  a : D → ℚ
  b : ℚ
  strict : Prop

noncomputable def Row.value {D : Type*} [Fintype D] (r : Row D) (x : D → ℝ) : ℝ :=
  (∑ j : D, (r.a j : ℝ) * x j) + (r.b : ℝ)

def Row.Holds {D : Type*} [Fintype D] (r : Row D) (x : D → ℝ) : Prop :=
  r.value x ≤ 0 ∧ (r.strict → r.value x < 0)

def Feasible {D : Type*} [Fintype D] (S : Finset (Row D)) : Prop :=
  ∃ x : D → ℝ, ∀ r ∈ S, r.Holds x

def DualCertificate {D : Type*} [Fintype D] (S : Finset (Row D)) : Prop :=
  ∃ w : Row D → ℚ,
    (∀ r ∈ S, 0 ≤ w r) ∧
    (∀ j : D, ∑ r ∈ S, w r * r.a j = 0) ∧
    (0 < ∑ r ∈ S, w r * r.b ∨
      (0 ≤ ∑ r ∈ S, w r * r.b ∧ ∃ r ∈ S, r.strict ∧ 0 < w r))

def opposite {D : Type*} (f : Row D) (p : Prop) : Row D where
  a := fun j => -f.a j
  b := -f.b
  strict := ¬ p

def UnionValues {D K : Type*} [Fintype D] (S : K → Finset (Row D)) (f : K → Row D) : Set ℝ :=
  {z | ∃ k : K, ∃ x : D → ℝ, (∀ r ∈ S k, r.Holds x) ∧ (f k).value x = z}

def shifted (S : Set ℝ) (t : ℝ) : Set ℝ := {z | ∃ a ∈ S, a - t = z}

structure AffineRepresentation (D K : Type*) [Fintype D] [Fintype K] (A B : Set ℝ) (τ η : ℝ) where
  SA : K → Finset (Row D)
  SB : K → Finset (Row D)
  fA : K → Row D
  fB : K → Row D
  exactA : UnionValues SA fA = shifted A τ
  exactB : UnionValues SB fB = shifted B (τ + η)


/-- **Unconditional Rational Motzkin Transposition & Polyhedral Threshold Certification Equivalence**:
(1) for every finite mixed weak/strict rational affine system `S : Finset (Row D)` over `D → ℝ`
(without compactness or boundedness), infeasibility over `ℝ^D` holds **if and only if** `S` admits
a rational nonnegative Motzkin dual multiplier certificate `DualCertificate S`; and
(2) for every bilateral threshold problem `Certified Ω L H h τ η ε` (`0 ≤ η`) represented by a
finite union of mixed polyhedral cells `AffineRepresentation D K (Avals ...) (Bvals ...) τ η`,
`Certified Ω L H h τ η ε` holds **if and only if** every cell `k : K` admits rational Motzkin
dual certificates on both negated threshold rows. -/
theorem motzkin_transposition_and_polyhedral_threshold_iff :
    (∀ {D : Type*} [Fintype D] (S : Finset (Row D)),
      ¬ Feasible S ↔ DualCertificate S) ∧
    (∀ {E D K : Type*} [Fintype D] [Fintype K]
      (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ),
      0 ≤ η →
      ∀ R : AffineRepresentation D K (Avals Ω H h τ η ε) (Bvals Ω L h τ ε) τ η,
        Certified Ω L H h τ η ε ↔
          (∀ k : K, DualCertificate (insert (opposite (R.fA k) False) (R.SA k))) ∧
          (∀ k : K, DualCertificate (insert (opposite (R.fB k) (0 < η)) (R.SB k)))) := by
  sorry

/-- **General-Domain `EReal` Threshold Certification & Topological Pathology Separations**:
`Certified Ω L H h τ η ε` (`0 ≤ η`) is equivalent to `esup Avals ≤ τ ∧ esup Bvals ≤ τ + η ∧
(0 < η → τ + η ∉ Bvals)` (collapsing to `esup Bvals < τ + η` under `CriticalAttainment`), while:
(1) strict `Safe`/`Viol` separation `2ε < |u - v|` fails on connected `intervalModel` yet
succeeds on disconnected `gapModel` without any uniform strict gap `d > 2`;
(2) arbitrarily large state diameter `R - 10` (`R > 30`) is certified under a zero-information
sensor `h = 0` on `branchModel R`; and
(3) `openModel` is bilaterally certified even though `IsLUB (Bvals openModel id id 0 (1/2)) 1`
is unattained (`1 ∉ Bvals openModel id id 0 (1/2)`). -/
theorem general_domain_certification_ereal_and_topological_separation :
    (∀ {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ),
      0 ≤ η →
      (Certified Ω L H h τ η ε ↔
        esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
        esup (Bvals Ω L h τ ε) ≤ ((τ + η : ℝ) : EReal) ∧
        (0 < η → τ + η ∉ Bvals Ω L h τ ε)) ∧
      (0 < η → CriticalAttainment (Bvals Ω L h τ ε) (τ + η) →
        (Certified Ω L H h τ η ε ↔
          esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
          esup (Bvals Ω L h τ ε) < ((τ + η : ℝ) : EReal)))) ∧
    ((∀ v ∈ Safe intervalModel id 5 2, ∀ u ∈ Viol intervalModel id 5 2,
        2 * (19 / 10 : ℝ) < |u - v|) ∧
      ¬ Certified intervalModel id id id 5 2 (19 / 10) ∧
      Certified gapModel id id id 5 2 1 ∧
      ∀ d : ℝ, 2 < d → ∃ u ∈ gapModel, ∃ v ∈ Safe gapModel id 5 2, 5 < u ∧ |u - v| < d) ∧
    (∀ R : ℝ, 30 < R →
      Certified (branchModel R) id id (fun _ => 0) 5 2 0 ∧
      ∃ x ∈ branchModel R, ∃ y ∈ branchModel R, |x - y| = R - 10) ∧
    (Certified openModel id id id 0 1 (1 / 2) ∧
      IsLUB (Bvals openModel id id 0 (1 / 2)) (1 : ℝ) ∧
      (1 : ℝ) ∉ Bvals openModel id id 0 (1 / 2)) := by
  sorry

/-- **`q`-Relaxed Reserve Impossibility & Exact Residual Conflict-Budget Equivalence**:
(1) `updated P s Θ (q + 1) T` decomposes into the persistent `q`-failure reserve `qRelax P s Θ q`
union `qRelax P s Θ (q + 1) ∩ T`, so any nonempty `q`-failure reserve blocks single-channel
bilateral certification at budget `q + 1`; and
(2) across arbitrary finite channel sets `I` and observation alphabets `Y` with nonempty prediction
tubes `U, V : I → Set Y`, joint outlier compatibility at residual budgets `(q - du, q - dv)` holds
**if and only if** `(conflicts U V).card ≤ (q - du) + (q - dv)` (yielding `2q + 1 ≤ M` sharpness). -/
theorem q_relaxed_reserve_impossibility_and_exact_conflict_budget :
    (∀ {E I Y : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ)
      (L H : E → ℝ) (τ η : ℝ) (T : Y → Set E),
      (∀ T₀ : Set E, updated P s Θ (q + 1) T₀ = qRelax P s Θ q ∪ (qRelax P s Θ (q + 1) ∩ T₀)) ∧
      ((∀ x ∈ P, L x ≤ H x) →
        (qRelax P s Θ q).Nonempty →
        (Safe (qRelax P s Θ (q + 1)) H τ η).Nonempty →
        (Viol (qRelax P s Θ (q + 1)) L τ η).Nonempty →
        (∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y) →
        ¬ ((∀ v ∈ Safe (qRelax P s Θ (q + 1)) H τ η, ∀ y, v ∈ T y →
              ∀ x ∈ updated P s Θ (q + 1) (T y), H x ≤ τ) ∧
           (∀ u ∈ Viol (qRelax P s Θ (q + 1)) L τ η, ∀ y, u ∈ T y →
              ∀ x ∈ updated P s Θ (q + 1) (T y), τ < L x)))) ∧
    (∀ {I Y : Type*} [Fintype I] (U V : I → Set Y) (q du dv : ℕ),
      du ≤ q → dv ≤ q → (∀ i, (U i).Nonempty) → (∀ i, (V i).Nonempty) →
      (Compatible U V (q - du) (q - dv) ↔ (conflicts U V).card ≤ (q - du) + (q - dv)) ∧
      ((∃ y : I → Y, du + (rejected U y).card ≤ q ∧ dv + (rejected V y).card ≤ q) ↔
        (conflicts U V).card ≤ (q - du) + (q - dv))) ∧
    (∀ M q : ℕ,
      (¬ Compatible (fun _ : Fin M => ({false} : Set Bool))
          (fun _ : Fin M => ({true} : Set Bool)) q q) ↔ 2 * q + 1 ≤ M) := by
  sorry

/-- **Majority Metric Contraction Dichotomy (`2δ` Star Bound vs. `δ` Pairwise-Overlap Bound)**:
on any pseudo-metric state space `E`, if `q < G.card` (`G ⊆ s`) and every good tube `Θ i` (`i ∈ G`)
has diameter `≤ δ` around a common state `c ∈ Θ i`, then `qRelax P s Θ q` has diameter `≤ 2 * δ`
— and `2 * δ` is **sharp** when `G.card ≤ 2 * q` (`tripleRelax` achieves `|x - y| = 2 * δ > δ` for
all `δ > 0`) — whereas strengthening good-channel majority to `2 * q < G.card` forces a common good
channel for every pair in `qRelax P s Θ q` and contracts the diameter strictly to `≤ δ`. -/
theorem majority_metric_contraction_dichotomy_2delta_vs_delta :
    (∀ {E I : Type*} [PseudoMetricSpace E]
      (P : Set E) (s G : Finset I) (Θ : I → Set E) (q : ℕ) (δ : ℝ) (c : E),
      G ⊆ s → q < G.card → (∀ i ∈ G, c ∈ Θ i) →
      (∀ i ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ i, dist x y ≤ δ) →
      ∀ x ∈ qRelax P s Θ q, ∀ y ∈ qRelax P s Θ q, dist x y ≤ 2 * δ) ∧
    (∀ δ : ℝ, 0 < δ →
      ∃ x ∈ tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ) (Set.Icc (-δ) δ),
        ∃ y ∈ tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ) (Set.Icc (-δ) δ),
          |x - y| = 2 * δ ∧ δ < |x - y|) ∧
    (∀ {E I : Type*} [PseudoMetricSpace E]
      (P : Set E) (s G : Finset I) (Θ : I → Set E) (q : ℕ) (δ : ℝ),
      G ⊆ s → 2 * q < G.card →
      (∀ i ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ i, dist x y ≤ δ) →
      ∀ x ∈ qRelax P s Θ q, ∀ y ∈ qRelax P s Θ q,
        (∃ i ∈ G, x ∈ Θ i ∧ y ∈ Θ i) ∧ dist x y ≤ δ) := by
  sorry

end PolyhedralThresholdCert

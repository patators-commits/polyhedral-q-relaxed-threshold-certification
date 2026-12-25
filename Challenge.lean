module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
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
# Constructive Rational Motzkin Transposition, End-to-End `q`-Relaxed Multi-Sensor Polyhedral Threshold Certification, and Metric Consensus Dichotomies

Standalone statement surface formalizing:
1. Unconditional rational Motzkin transposition equivalence (`(¬ Feasible S ↔ DualCertificate S) ∧
   (Feasible S ↔ FeasibleQ S)`) proved constructively via variable-by-variable Fourier–Motzkin
   elimination (formalizing Motzkin 1936);
2. Necessary-and-sufficient rational dual certification of `q`-relaxed multi-sensor threshold
   estimation across finite unions of polyhedral cells (`QRobustCertified`, adapting Chapter 5 of
   `doi:10.5281/zenodo.25601139` within the guaranteed set-membership framework surveyed by
   Milanese–Vicino 1991 and extended to `q`-relaxed estimation by Jaulin–Walter 1993): for any
   `q`-consistent state `(k, x)`, `QRobustCertified` triggers `CertSafe` (`H ≤ τ`) when `Safe` holds
   (`(H k).value x ≤ τ - η`) and triggers `CertViol` (`τ < L`) when `Viol` holds
   (`τ + η < (L k).value x`, strict inequality, whereas live measurements from states satisfying
   neither trigger can remain undecided); proves the exact `2q`-conflict sensor bridge,
   unconditional verdict disjointness (`¬ (CertSafe ∧ CertViol)`), Motzkin-certifiable model
   well-formedness (`WF ↔ ∀ k, DualCertificate (wfSystem P L H k)`), honest-subset measurement
   liveness, and end-to-end equivalence `QRobustCertified ↔ DualCertificate` over explicit paired
   systems `pairedSafeSys` and `pairedViolSys` on `Row (D ⊕ D)`;
3. Unconditional `q`-relaxed reserve decomposition at budget `q + 1`
   (`updated P s Θ (q + 1) T₀ = qRelax P s Θ q ∪ (qRelax P s Θ (q + 1) ∩ T₀)`), conditional
   single-channel bilateral certification impossibility (under ordered bounds `L x ≤ H x` on `P`,
   nonempty `q`-reserve `qRelax P s Θ q`, nonempty `ScalarSafe` and `ScalarViol` subsets of
   `qRelax P s Θ (q + 1)`—where `ScalarViol` includes boundary equality `τ + η ≤ L x` when `0 < η`
   and strict `τ < L x` when `η = 0`, contrasting with strict `Viol` above—and observation-tube
   coverage `∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y`), and exact combinatorial residual
   conflict-budget solvability under `du ≤ q`, `dv ≤ q`, and nonempty channel tubes `U i`, `V i`
   (`Compatible U V (q - du) (q - dv) ↔ |conflicts U V| ≤ (q - du) + (q - dv)`, with `2q + 1 ≤ M`
   as the full-budget `(q, q)` corollary for disjoint Boolean singleton predictions on every channel); and
4. The sharp `2δ` star diameter bound (`q < |G|`) versus strict `δ` pairwise-overlap contraction
   (`2q < |G|`) on `q`-relaxed pseudo-metric state spaces.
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

/-! ### General `q`-Relaxed Outlier Sets and Metric Contraction Tube Families -/

def ScalarSafe {E : Type*} (Ω : Set E) (H : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | H x ≤ τ - η}

def ScalarViol {E : Type*} (Ω : Set E) (L : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | (0 < η ∧ τ + η ≤ L x) ∨ (η = 0 ∧ τ < L x)}

def failures {E I : Type*} (s : Finset I) (Θ : I → Set E) (x : E) : Finset I :=
  s.filter fun i => x ∉ Θ i

def qRelax {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) : Set E :=
  {x ∈ P | (failures s Θ x).card ≤ q}

def updated {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) (T : Set E) : Set E :=
  {x ∈ P | (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ q}

def triple (A B C : Set ℝ) : ℕ → Set ℝ :=
  fun i => if i = 0 then A else if i = 1 then B else C

def tripleRelax (A B C : Set ℝ) : Set ℝ :=
  qRelax Set.univ ({0, 1, 2} : Finset ℕ) (triple A B C) 1

def conflicts {I Y : Type*} [Fintype I] (U V : I → Set Y) : Finset I :=
  Finset.univ.filter fun i => ¬ ∃ z, z ∈ U i ∧ z ∈ V i

def rejected {I Y : Type*} [Fintype I] (U : I → Set Y) (y : I → Y) : Finset I :=
  Finset.univ.filter fun i => y i ∉ U i

def Compatible {I Y : Type*} [Fintype I] (U V : I → Set Y) (r t : ℕ) : Prop :=
  ∃ y : I → Y, (rejected U y).card ≤ r ∧ (rejected V y).card ≤ t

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

/-- **`q`-Relaxed Reserve Decomposition, Conditional Single-Channel Impossibility & Residual Conflict-Budget Equivalence**:
(1) unconditionally, `updated P s Θ (q + 1) T₀` decomposes into the persistent `q`-failure reserve
`qRelax P s Θ q` union `qRelax P s Θ (q + 1) ∩ T₀`; consequently, under ordered prior bounds
`∀ x ∈ P, L x ≤ H x`, a nonempty `q`-reserve `(qRelax P s Θ q).Nonempty`, nonempty safe and
violating target sets `ScalarSafe` and `ScalarViol` inside `qRelax P s Θ (q + 1)` (note that
`ScalarViol` includes boundary equality `τ + η ≤ L x` when `0 < η` and `τ < L x` when `η = 0`,
unlike strict `Viol` in `QRobustCertified`), and observation-tube coverage
`∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y`, single-channel bilateral certification at budget
`q + 1` is impossible;
(2) across arbitrary finite channel sets `I` and observation alphabets `Y`, assuming `du ≤ q`,
`dv ≤ q`, and nonempty prediction tubes `(U i).Nonempty` and `(V i).Nonempty` on every channel,
joint outlier compatibility at residual budgets `(q - du, q - dv)` (equivalently `du + |rejected U y| ≤ q`
and `dv + |rejected V y| ≤ q`) holds **if and only if** `(conflicts U V).card ≤ (q - du) + (q - dv)`; and
(3) for two full budgets `(q, q)` (`du = dv = 0`) and disjoint Boolean singleton predictions `{false}`
vs. `{true}` on every channel of `Fin M`, incompatibility holds **if and only if** `2 * q + 1 ≤ M`. -/
theorem q_relaxed_reserve_impossibility_and_exact_conflict_budget :
    (∀ {E I Y : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ)
      (L H : E → ℝ) (τ η : ℝ) (T : Y → Set E),
      (∀ T₀ : Set E, updated P s Θ (q + 1) T₀ = qRelax P s Θ q ∪ (qRelax P s Θ (q + 1) ∩ T₀)) ∧
      ((∀ x ∈ P, L x ≤ H x) →
        (qRelax P s Θ q).Nonempty →
        (ScalarSafe (qRelax P s Θ (q + 1)) H τ η).Nonempty →
        (ScalarViol (qRelax P s Θ (q + 1)) L τ η).Nonempty →
        (∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y) →
        ¬ ((∀ v ∈ ScalarSafe (qRelax P s Θ (q + 1)) H τ η, ∀ y, v ∈ T y →
              ∀ x ∈ updated P s Θ (q + 1) (T y), H x ≤ τ) ∧
           (∀ u ∈ ScalarViol (qRelax P s Θ (q + 1)) L τ η, ∀ y, u ∈ T y →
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

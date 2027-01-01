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
# Rational Motzkin Transposition, Polyhedral Thresholds, and Minimax Estimation

Statement interface for three declarations implemented in `Solution` via `comparator.json`.
The `sorry` placeholders in this interface are not proof implementations.

Rows encode `∑ i, a_i x_i + b ≥ 0`, with strict positivity for strict rows.
State coordinates `D` are finite; cells contain finitely many rational affine rows.
The threshold theorem permits arbitrary `K`; the minimax theorem requires finite `K`.
Baseline noise radii are nonnegative. Neither an upper bound on `q` nor a sign
condition on the threshold margin `η` is imposed.

`CertSafe` and `CertViol` include `WF` and `Live` guards. A consistent feasible state
with `H_k(x) ≤ τ - η` triggers universal safety `H ≤ τ`; one with `τ + η < L_k(x)`
triggers universal violation `τ < L`. Measurements with neither trigger may remain undecided.
`MinimaxBounded ... Δ` asserts the existence of a real-valued estimator enclosing
every consistent feasible target interval within half-width `Δ`. An agreement set
`G` is admissible when `M ≤ G.card + 2 * q`; `M - q` is natural subtraction.

The framework adapts Chapter 5 of `doi:10.5281/zenodo.25601139`, with set-membership
background from Milanese–Vicino (1991) and Jaulin–Walter (1993).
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
  else b ⟨i.val - M, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩
end

/-- Rational Motzkin transposition (1936): infeasibility is equivalent to a nonnegative
rational dual certificate, and real feasibility is equivalent to rational feasibility.
No compactness or boundedness hypothesis is required. -/
theorem rational_motzkin_transposition_iff {D : Type} [Fintype D] (S : Finset (Row D)) :
    (¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S) := by
  sorry

/-- `q`-relaxed threshold certification for an arbitrary family of rational polyhedral cells.
Two states share a consistent measurement exactly when they have at most `2 * q` conflicts.
The guarded verdicts are disjoint; `WF` is equivalent to cellwise Motzkin certificates,
and `Live` is equivalent to a feasible state with a clean subset of size `M - q`.
Robust certification is equivalent to certificates for every `wfSystem`, `pairedSafeSys`,
and `pairedViolSys`, over all cell pairs and admissible sensor subsets. -/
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

/-- Minimax diameter certification and sharp sensor-augmentation obstructions.
For finite cell families, the nine conjuncts assert:
1. Minimax and paired-diameter bounds are equivalent for every real `Δ`, without `WF`.
2. Rational bounds are equivalent to Motzkin certificates for paired diameter systems.
3. Under `WF`, `2 * Δ ≤ η` makes a minimax bound imply certification at every threshold.
4. For point targets, this implication is an equivalence when `η = 2 * Δ`.
5. A real bound exists exactly when all feasible admissible paired systems have
   nonpositive target-difference slope along sensor-agreeing recession directions.
6. An unobservable recession ray with positive upper or negative lower target slope
   excludes every real bound; target-changing unobservable lineality excludes all
   rational threshold and margin guarantees.
7. One added sensor at budget `q + 1` gives the exact baseline-consistency decomposition,
   without a sign condition on its noise radius.
8. Adding `r ≤ 2 * s` sensors at budget `q + s` preserves baseline conflict pairs;
   augmented minimax and threshold guarantees therefore imply baseline guarantees.
9. For a point target separating two feasible states, `2 * q` baseline and `r` added
   noiseless copies at budget `q + s` admit zero-error recovery iff `2 * s + 1 ≤ r`. -/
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

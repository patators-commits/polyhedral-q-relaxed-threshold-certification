module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Open-Closed Threshold Certification on General Domains, `q`-Relaxed Reserve Impossibility, and the `2q + 1` Majority Consensus Threshold

Standalone statement surface formalizing guaranteed set-membership threshold certification
(in the sense of Milanese–Vicino and Jaulin–Walter) under bounded observation noise and
`q`-relaxed outlier budgets across arbitrary disconnected or unbounded state domains.
-/

namespace PolyhedralThresholdCert

open scoped BigOperators Classical

def Fiber {E : Type*} (Ω : Set E) (h : E → ℝ) (ε y : ℝ) : Set E :=
  {x ∈ Ω | |y - h x| ≤ ε}

def Safe {E : Type*} (Ω : Set E) (H : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | H x ≤ τ - η}

def Viol {E : Type*} (Ω : Set E) (L : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | (0 < η ∧ τ + η ≤ L x) ∨ (η = 0 ∧ τ < L x)}

def Certified {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) : Prop :=
  (∀ v ∈ Safe Ω H τ η, ∀ y, |y - h v| ≤ ε → ∀ u ∈ Fiber Ω h ε y, H u ≤ τ) ∧
  (∀ u ∈ Viol Ω L τ η, ∀ y, |y - h u| ≤ ε → ∀ v ∈ Fiber Ω h ε y, τ < L v)

def Avals {E : Type*} (Ω : Set E) (H h : E → ℝ) (τ η ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Safe Ω H τ η, |h u - h v| ≤ 2 * ε ∧ H u = z}

def Bvals {E : Type*} (Ω : Set E) (L h : E → ℝ) (τ ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Ω, |h u - h v| ≤ 2 * ε ∧ L v ≤ τ ∧ L u = z}

noncomputable def esup (S : Set ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' S)

noncomputable def failures {E I : Type*} (s : Finset I) (Θ : I → Set E) (x : E) : Finset I :=
  s.filter fun i => x ∉ Θ i

def qRelax {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) : Set E :=
  {x ∈ P | (failures s Θ x).card ≤ q}

def updated {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) (T : Set E) : Set E :=
  {x ∈ P | (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ q}

noncomputable def rejected {I Y : Type*} [Fintype I] (U : I → Set Y) (y : I → Y) : Finset I :=
  Finset.univ.filter fun i => y i ∉ U i

def Compatible {I Y : Type*} [Fintype I] (U V : I → Set Y) (r t : ℕ) : Prop :=
  ∃ y : I → Y, (rejected U y).card ≤ r ∧ (rejected V y).card ≤ t


/-- Exact `2ε` fiber-separation equivalence for open-closed bilateral threshold certification
and unavoidable dead-band obstruction whenever `L θ ≤ τ < H θ`. -/
theorem certified_iff_and_dead_band {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) :
    (Certified Ω L H h τ η ε ↔
      (∀ u ∈ Ω, ∀ v ∈ Safe Ω H τ η, |h u - h v| ≤ 2 * ε → H u ≤ τ) ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, |h u - h v| ≤ 2 * ε → L v ≤ τ →
        (0 < η → L u < τ + η) ∧ (η = 0 → L u ≤ τ))) ∧
    (∀ θ ∈ Ω, L θ ≤ τ → τ < H θ → ∀ y : ℝ, |y - h θ| ≤ ε →
      (¬ ∀ x ∈ Fiber Ω h ε y, H x ≤ τ) ∧ (¬ ∀ x ∈ Fiber Ω h ε y, τ < L x)) := by
  sorry

/-- Extended-real (`EReal`) supremum characterization of bilateral threshold certification
requiring no compactness, connectedness, or supremum-attainment assumptions on `Ω`. -/
theorem certified_iff_ereal_sup {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H h τ η ε ↔
      esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
      esup (Bvals Ω L h τ ε) ≤ ((τ + η : ℝ) : EReal) ∧
      (0 < η → τ + η ∉ Bvals Ω L h τ ε) := by
  sorry

/-- **`q`-Relaxed Reserve Impossibility Theorem**: if the `q`-failure reserve `qRelax P s Θ q`
is nonempty while both safe and violating states exist at budget `q + 1`, no single additional
observation family `T : Y → Set E` can bilaterally certify the updated `(q + 1)`-relaxed set. -/
theorem reserve_blocks_bilateral_certification {E I Y : Type*}
    (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) (L H : E → ℝ) (τ η : ℝ)
    (hLH : ∀ x ∈ P, L x ≤ H x)
    (hr : (qRelax P s Θ q).Nonempty)
    (hs : (Safe (qRelax P s Θ (q + 1)) H τ η).Nonempty)
    (hv : (Viol (qRelax P s Θ (q + 1)) L τ η).Nonempty)
    (T : Y → Set E)
    (hreal : ∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y) :
    ¬ ((∀ v ∈ Safe (qRelax P s Θ (q + 1)) H τ η, ∀ y, v ∈ T y →
          ∀ x ∈ updated P s Θ (q + 1) (T y), H x ≤ τ) ∧
       (∀ u ∈ Viol (qRelax P s Θ (q + 1)) L τ η, ∀ y, u ∈ T y →
          ∀ x ∈ updated P s Θ (q + 1) (T y), τ < L x)) := by
  sorry

/-- Metric diameter contraction on `qRelax P s Θ q` under `2q + 1 ≤ |s|` and `(s \ G).card ≤ q`,
paired with the exact residual-separation threshold `2q + 1 ≤ M`. -/
theorem majority_diameter_and_exact_2q_plus_1 {E I : Type*} [PseudoMetricSpace E]
    (P : Set E) (s G : Finset I) (Θ : I → Set E) (q M : ℕ) (δ : ℝ)
    (hG : G ⊆ s) (hout : (s \ G).card ≤ q) (hCard : 2 * q + 1 ≤ s.card)
    (hd : ∀ i ∈ G, ∀ j ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ j, dist x y ≤ δ) :
    (∀ x ∈ qRelax P s Θ q, ∀ y ∈ qRelax P s Θ q, dist x y ≤ δ) ∧
    ((¬ Compatible (fun _ : Fin M => ({false} : Set Bool))
        (fun _ : Fin M => ({true} : Set Bool)) q q) ↔ 2 * q + 1 ≤ M) := by
  sorry

/-- Nonnegative Farkas dual-multiplier soundness for mixed weak/strict finite affine inequality
systems over `D → ℝ` without boundedness or compactness hypotheses. -/
theorem farkas_dual_certificate_soundness {D : Type*} [Fintype D] (m : ℕ)
    (a : Fin m → D → ℚ) (b : Fin m → ℚ) (strict : Fin m → Prop)
    (w : Fin m → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ j : D, ∑ i : Fin m, w i * a i j = 0)
    (hpos : 0 < ∑ i : Fin m, w i * b i ∨
      (0 ≤ ∑ i : Fin m, w i * b i ∧ ∃ i : Fin m, strict i ∧ 0 < w i)) :
    ¬ ∃ x : D → ℝ, ∀ i : Fin m,
      ((∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ) ≤ 0) ∧
      (strict i → (∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ) < 0) := by
  sorry

end PolyhedralThresholdCert

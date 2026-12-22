module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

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

end PolyhedralThresholdCert

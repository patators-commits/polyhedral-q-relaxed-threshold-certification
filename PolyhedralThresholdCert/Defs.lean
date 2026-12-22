module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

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

end PolyhedralThresholdCert

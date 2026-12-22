module

public import Mathlib

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace PolyhedralThresholdCert.Core
/-! ## 1. Threshold certification -/

section Certification

variable {E : Type*}

def Fiber (Ω : Set E) (h : E → ℝ) (ε y : ℝ) : Set E :=
  {x ∈ Ω | |y - h x| ≤ ε}

def Safe (Ω : Set E) (H : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω | H x ≤ τ - η}

def Viol (Ω : Set E) (L : E → ℝ) (τ η : ℝ) : Set E :=
  {x ∈ Ω |
    (0 < η ∧ τ + η ≤ L x) ∨
    (η = 0 ∧ τ < L x)}

def Certified
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) : Prop :=
  (∀ v ∈ Safe Ω H τ η, ∀ y, |y - h v| ≤ ε →
    ∀ u ∈ Fiber Ω h ε y, H u ≤ τ) ∧
  (∀ u ∈ Viol Ω L τ η, ∀ y, |y - h u| ≤ ε →
    ∀ v ∈ Fiber Ω h ε y, τ < L v)

structure ValidData
    (Ω : Set E) (L H : E → ℝ) (η ε : ℝ) : Prop where
  nonempty : Ω.Nonempty
  ordered : ∀ x ∈ Ω, L x ≤ H x
  margin : 0 ≤ η
  error : 0 ≤ ε

theorem common_observation_iff (a b ε : ℝ) :
    (∃ y : ℝ, |y - a| ≤ ε ∧ |y - b| ≤ ε) ↔
      |a - b| ≤ 2 * ε := by
  constructor
  · rintro ⟨y, ha, hb⟩
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    refine ⟨(a + b) / 2, ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem observation_exists
    (h : E → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (x : E) :
    ∃ y : ℝ, |y - h x| ≤ ε := by
  exact ⟨h x, by simpa using hε⟩

theorem sharp_boundary :
    (∃ y : ℝ, |y - 0| ≤ 1 ∧ |y - 2| ≤ 1) ∧
      ¬ |(0 : ℝ) - 2| < 2 * 1 := by
  constructor
  · exact ⟨1, by norm_num, by norm_num⟩
  · norm_num

theorem certified_iff
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) :
    Certified Ω L H h τ η ε ↔
      (∀ u ∈ Ω, ∀ v ∈ Safe Ω H τ η,
        |h u - h v| ≤ 2 * ε → H u ≤ τ) ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω,
        |h u - h v| ≤ 2 * ε → L v ≤ τ →
          (0 < η → L u < τ + η) ∧
          (η = 0 → L u ≤ τ)) := by
  constructor
  · rintro ⟨hs, hv⟩
    constructor
    · intro u hu v hvs hc
      obtain ⟨y, hyu, hyv⟩ :=
        (common_observation_iff (h u) (h v) ε).mpr hc
      exact hs v hvs y hyv u ⟨hu, hyu⟩
    · intro u hu v hvΩ hc hl
      obtain ⟨y, hyu, hyv⟩ :=
        (common_observation_iff (h u) (h v) ε).mpr hc
      constructor
      · intro hη
        by_contra! hbad
        have ht := hv u ⟨hu, Or.inl ⟨hη, hbad⟩⟩
          y hyu v ⟨hvΩ, hyv⟩
        exact (not_lt_of_ge hl) ht
      · intro hη
        by_contra! hbad
        have ht := hv u ⟨hu, Or.inr ⟨hη, hbad⟩⟩
          y hyu v ⟨hvΩ, hyv⟩
        exact (not_lt_of_ge hl) ht
  · rintro ⟨ha, hb⟩
    constructor
    · intro v hvs y hyv u huf
      have hc :=
        (common_observation_iff (h u) (h v) ε).mp
          ⟨y, huf.2, hyv⟩
      exact ha u huf.1 v hvs hc
    · intro u huv y hyu v hvf
      have hc :=
        (common_observation_iff (h u) (h v) ε).mp
          ⟨y, hyu, hvf.2⟩
      by_contra! hl
      obtain ⟨hp, hz⟩ := hb u huv.1 v hvf.1 hc hl
      rcases huv.2 with ⟨hη, hL⟩ | ⟨hη, hL⟩
      · exact (not_lt_of_ge hL) (hp hη)
      · exact (not_lt_of_ge (hz hη)) hL

theorem dead_band
    (Ω : Set E) (L H h : E → ℝ) (τ ε : ℝ)
    {θ : E} (hθ : θ ∈ Ω)
    (hL : L θ ≤ τ) (hH : τ < H θ)
    {y : ℝ} (hy : |y - h θ| ≤ ε) :
    (¬ ∀ x ∈ Fiber Ω h ε y, H x ≤ τ) ∧
    (¬ ∀ x ∈ Fiber Ω h ε y, τ < L x) := by
  have hf : θ ∈ Fiber Ω h ε y := ⟨hθ, hy⟩
  exact ⟨fun hs => (not_lt_of_ge (hs θ hf)) hH,
    fun hv => (not_lt_of_ge hL) (hv θ hf)⟩

theorem exclusive_verdicts
    (S : Set E) (L H : E → ℝ) (τ : ℝ)
    (hne : S.Nonempty) (hLH : ∀ x ∈ S, L x ≤ H x) :
    ¬ ((∀ x ∈ S, H x ≤ τ) ∧ (∀ x ∈ S, τ < L x)) := by
  obtain ⟨x, hx⟩ := hne
  rintro ⟨hs, hv⟩
  exact (not_lt_of_ge ((hLH x hx).trans (hs x hx))) (hv x hx)

theorem constant_observation_iff
    (Ω : Set E) (L H : E → ℝ) (τ η ε c : ℝ)
    (hε : 0 ≤ ε) :
    Certified Ω L H (fun _ => c) τ η ε ↔
      ((Safe Ω H τ η).Nonempty → ∀ x ∈ Ω, H x ≤ τ) ∧
      ((Viol Ω L τ η).Nonempty → ∀ x ∈ Ω, τ < L x) := by
  have hc : |c - c| ≤ ε := by simpa using hε
  constructor
  · rintro ⟨hs, hv⟩
    constructor
    · rintro ⟨v, hvs⟩ x hx
      exact hs v hvs c hc x ⟨hx, hc⟩
    · rintro ⟨u, huv⟩ x hx
      exact hv u huv c hc x ⟨hx, hc⟩
  · rintro ⟨hs, hv⟩
    exact ⟨fun v hvs _ _ x hx => hs ⟨v, hvs⟩ x hx.1,
      fun u huv _ _ x hx => hv ⟨u, huv⟩ x hx.1⟩

end Certification

/-! ## 2. Extended-real extremal criterion -/

section Extrema

variable {E : Type*}

def Avals
    (Ω : Set E) (H h : E → ℝ) (τ η ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Safe Ω H τ η,
    |h u - h v| ≤ 2 * ε ∧ H u = z}

def Bvals
    (Ω : Set E) (L h : E → ℝ) (τ ε : ℝ) : Set ℝ :=
  {z | ∃ u ∈ Ω, ∃ v ∈ Ω,
    |h u - h v| ≤ 2 * ε ∧ L v ≤ τ ∧ L u = z}

def esup (S : Set ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' S)

theorem esup_le_iff (S : Set ℝ) (t : ℝ) :
    esup S ≤ (t : EReal) ↔ ∀ z ∈ S, z ≤ t := by
  constructor
  · intro h z hz
    have hm : (z : EReal) ∈
        (fun x : ℝ => (x : EReal)) '' S := ⟨z, hz, rfl⟩
    have he : (z : EReal) ≤ (t : EReal) :=
      (le_sSup hm).trans h
    exact_mod_cast he
  · intro h
    unfold esup
    apply sSup_le
    rintro _ ⟨z, hz, rfl⟩
    dsimp
    exact_mod_cast h z hz

theorem le_esup_of_mem {S : Set ℝ} {z : ℝ} (hz : z ∈ S) :
    (z : EReal) ≤ esup S := by
  unfold esup
  apply le_sSup
  exact ⟨z, hz, rfl⟩

theorem esup_empty : esup ∅ = ⊥ := by
  simp [esup]

theorem esup_of_greatest
    {S : Set ℝ} {z : ℝ} (hz : z ∈ S)
    (hu : ∀ x ∈ S, x ≤ z) :
    esup S = (z : EReal) := by
  exact le_antisymm ((esup_le_iff S z).mpr hu)
    (le_esup_of_mem hz)

theorem certified_iff_values
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H h τ η ε ↔
      (∀ z ∈ Avals Ω H h τ η ε, z ≤ τ) ∧
      (∀ z ∈ Bvals Ω L h τ ε, z ≤ τ + η) ∧
      (0 < η → τ + η ∉ Bvals Ω L h τ ε) := by
  rw [certified_iff]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, hc, rfl⟩
      exact ha u hu v hv hc
    · rintro _ ⟨u, hu, v, hv, hc, hl, rfl⟩
      obtain ⟨hp, hz⟩ := hb u hu v hv hc hl
      rcases hη.eq_or_lt with hzero | hpos
      · have htt := hz hzero.symm
        linarith
      · exact (hp hpos).le
    · intro hp
      rintro ⟨u, hu, v, hv, hc, hl, he⟩
      have ht := (hb u hu v hv hc hl).1 hp
      linarith
  · rintro ⟨ha, hb, hn⟩
    constructor
    · intro u hu v hv hc
      exact ha (H u) ⟨u, hu, v, hv, hc, rfl⟩
    · intro u hu v hv hc hl
      have hm : L u ∈ Bvals Ω L h τ ε :=
        ⟨u, hu, v, hv, hc, hl, rfl⟩
      have ht := hb (L u) hm
      constructor
      · intro hp
        apply lt_of_le_of_ne ht
        intro he
        exact hn hp (he ▸ hm)
      · intro hz
        linarith

theorem certified_iff_esup
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H h τ η ε ↔
      esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
      esup (Bvals Ω L h τ ε) ≤ ((τ + η : ℝ) : EReal) ∧
      (0 < η → τ + η ∉ Bvals Ω L h τ ε) := by
  rw [esup_le_iff, esup_le_iff]
  exact certified_iff_values Ω L H h τ η ε hη

theorem certified_iff_eta_zero
    (Ω : Set E) (L H h : E → ℝ) (τ ε : ℝ) :
    Certified Ω L H h τ 0 ε ↔
      esup (Avals Ω H h τ 0 ε) ≤ (τ : EReal) ∧
      esup (Bvals Ω L h τ ε) ≤ (τ : EReal) := by
  simpa using certified_iff_esup Ω L H h τ 0 ε le_rfl

def CriticalAttainment (S : Set ℝ) (t : ℝ) : Prop :=
  esup S = (t : EReal) → t ∈ S

theorem strict_of_critical_attainment
    (S : Set ℝ) (t : ℝ) (hat : CriticalAttainment S t) :
    (esup S ≤ (t : EReal) ∧ t ∉ S) ↔
      esup S < (t : EReal) := by
  constructor
  · rintro ⟨hle, hn⟩
    exact lt_of_le_of_ne hle (fun he => hn (hat he))
  · intro hlt
    exact ⟨hlt.le, fun hm =>
      (not_le_of_gt hlt) (le_esup_of_mem hm)⟩

theorem certified_iff_strict_sup
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 < η)
    (hat : CriticalAttainment (Bvals Ω L h τ ε) (τ + η)) :
    Certified Ω L H h τ η ε ↔
      esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
      esup (Bvals Ω L h τ ε) < ((τ + η : ℝ) : EReal) := by
  rw [certified_iff_esup Ω L H h τ η ε hη.le]
  constructor
  · rintro ⟨ha, hb, hn⟩
    exact ⟨ha,
      (strict_of_critical_attainment _ _ hat).mp ⟨hb, hn hη⟩⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨hle, hn⟩ :=
      (strict_of_critical_attainment _ _ hat).mpr hb
    exact ⟨ha, hle, fun _ => hn⟩

end Extrema

/-! ## 3. Exact counterexamples -/

section Examples

def intervalModel : Set ℝ := Set.Icc 0 10

def gapModel : Set ℝ :=
  Set.Icc 0 6 ∪ Set.Icc 8 10

def branchModel (R : ℝ) : Set ℝ :=
  Set.Icc (-R) (-R + 10) ∪ Set.Icc (-20) (-10)

def openModel : Set ℝ :=
  Set.Ico (-2) 1 ∪ {3}

theorem T1_extreme_separation :
    ∀ v ∈ Safe intervalModel id 5 2,
      ∀ u ∈ Viol intervalModel id 5 2,
        2 * (19 / 10 : ℝ) < |u - v| := by
  intro v hv u hu
  have hv' : v ≤ 5 - 2 := hv.2
  have hu' : (0 < (2 : ℝ) ∧ 5 + 2 ≤ u) ∨
      ((2 : ℝ) = 0 ∧ 5 < u) := hu.2
  rcases hu' with ⟨_, h⟩ | ⟨h, _⟩
  · have ha := le_abs_self (u - v)
    linarith
  · norm_num at h

theorem T1_failure :
    ¬ Certified intervalModel id id id 5 2 (19 / 10) := by
  intro hc
  have hv : (3 : ℝ) ∈ Safe intervalModel id 5 2 := by
    norm_num [Safe, intervalModel]
  have hy : |(49 / 10 : ℝ) - id 3| ≤ 19 / 10 := by
    norm_num
  have hu : (34 / 5 : ℝ) ∈
      Fiber intervalModel id (19 / 10) (49 / 10) := by
    norm_num [Fiber, intervalModel]
  have hbad := hc.1 3 hv (49 / 10) hy (34 / 5) hu
  norm_num at hbad

theorem T1_connected_boundary :
    ¬ Certified intervalModel id id id 5 2 1 := by
  intro hc
  have hu : (7 : ℝ) ∈ Viol intervalModel id 5 2 := by
    norm_num [Viol, intervalModel]
  have hv : (5 : ℝ) ∈ Fiber intervalModel id 1 6 := by
    norm_num [Fiber, intervalModel]
  have ht := hc.2 7 hu 6 (by norm_num) 5 hv
  norm_num at ht

theorem T2_certified :
    Certified gapModel id id id 5 2 1 := by
  rw [certified_iff]
  constructor
  · intro u _ v hv hc
    have hv' : v ≤ 5 - 2 := hv.2
    change |u - v| ≤ 2 * 1 at hc
    obtain ⟨_, h⟩ := abs_le.mp hc
    change u ≤ 5
    linarith
  · intro u hu v _ hc hl
    change |u - v| ≤ 2 * 1 at hc
    change v ≤ 5 at hl
    obtain ⟨_, h⟩ := abs_le.mp hc
    have hmem : (0 ≤ u ∧ u ≤ 6) ∨ (8 ≤ u ∧ u ≤ 10) := hu
    change (0 < (2 : ℝ) → u < 5 + 2) ∧
      ((2 : ℝ) = 0 → u ≤ 5)
    rcases hmem with ⟨_, h6⟩ | ⟨h8, _⟩
    · constructor <;> intro hh <;> linarith
    · exfalso
      linarith

theorem T2_A :
    esup (Avals gapModel id id 5 2 1) = ((5 : ℝ) : EReal) := by
  apply esup_of_greatest
  · refine ⟨5, ?_, 3, ?_, ?_, rfl⟩
    · norm_num [gapModel]
    · norm_num [Safe, gapModel]
    · norm_num
  · exact ((certified_iff_values gapModel id id id 5 2 1
      (by norm_num)).mp T2_certified).1

theorem T2_B :
    esup (Bvals gapModel id id 5 1) = ((6 : ℝ) : EReal) := by
  apply esup_of_greatest
  · refine ⟨6, ?_, 5, ?_, ?_, ?_, rfl⟩
    · norm_num [gapModel]
    · norm_num [gapModel]
    · norm_num
    · norm_num
  · rintro _ ⟨u, hu, v, _, hc, hl, rfl⟩
    change |u - v| ≤ 2 * 1 at hc
    change v ≤ 5 at hl
    change u ≤ 6
    obtain ⟨_, hd⟩ := abs_le.mp hc
    have hmem : (0 ≤ u ∧ u ≤ 6) ∨ (8 ≤ u ∧ u ≤ 10) := hu
    rcases hmem with ⟨_, h6⟩ | ⟨h8, _⟩
    · exact h6
    · linarith

theorem T2_no_uniform_strict_gap :
    ∀ d : ℝ, 2 < d →
      ∃ u ∈ gapModel, ∃ v ∈ Safe gapModel id 5 2,
        5 < u ∧ |u - v| < d := by
  intro d hd
  let u := min 6 ((d + 8) / 2)
  have h5 : 5 < u := by
    dsimp [u]
    exact lt_min (by norm_num) (by linarith)
  have h6 : u ≤ 6 := min_le_left _ _
  have hd' : u ≤ (d + 8) / 2 := min_le_right _ _
  refine ⟨u, Or.inl ⟨by linarith, h6⟩, 3, ?_, h5, ?_⟩
  · norm_num [Safe, gapModel]
  · rw [abs_of_nonneg (show 0 ≤ u - 3 by linarith)]
    linarith

theorem T3_zero_observation (R : ℝ) (hR : 30 < R) :
    (∀ x ∈ branchModel R, x ≤ 5) ∧
    Certified (branchModel R) id id (fun _ => 0) 5 2 0 ∧
    ∃ x ∈ branchModel R, ∃ y ∈ branchModel R,
      |x - y| = R - 10 := by
  have hs : ∀ x ∈ branchModel R, x ≤ -10 := by
    intro x hx
    have hm : (-R ≤ x ∧ x ≤ -R + 10) ∨
        (-20 ≤ x ∧ x ≤ -10) := hx
    rcases hm with ⟨_, hx'⟩ | ⟨_, hx'⟩ <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    linarith [hs x hx]
  · rw [constant_observation_iff
      (branchModel R) id id 5 2 0 0 le_rfl]
    constructor
    · intro _ x hx
      change x ≤ 5
      linarith [hs x hx]
    · rintro ⟨u, hu⟩
      have h := hs u hu.1
      have hv : (0 < (2 : ℝ) ∧ 5 + 2 ≤ u) ∨
          ((2 : ℝ) = 0 ∧ 5 < u) := hu.2
      rcases hv with ⟨_, h'⟩ | ⟨h', _⟩ <;> exfalso <;> linarith
  · refine ⟨-R, Or.inl ⟨le_rfl, by linarith⟩,
      -10, Or.inr ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [abs_of_nonpos (show -R - -10 ≤ 0 by linarith)]
    ring

theorem T3_diameter_upper (R : ℝ) (hR : 30 < R) :
    ∀ x ∈ branchModel R, ∀ y ∈ branchModel R,
      |x - y| ≤ R - 10 := by
  have hb : ∀ x ∈ branchModel R, -R ≤ x ∧ x ≤ -10 := by
    intro x hx
    have hm : (-R ≤ x ∧ x ≤ -R + 10) ∨
        (-20 ≤ x ∧ x ≤ -10) := hx
    rcases hm with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      constructor <;> linarith
  intro x hx y hy
  obtain ⟨hx₁, hx₂⟩ := hb x hx
  obtain ⟨hy₁, hy₂⟩ := hb y hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem T3_B :
    esup (Bvals (branchModel 100) id (fun _ => 0) 5 0) =
      ((-10 : ℝ) : EReal) := by
  apply esup_of_greatest
  · refine ⟨-10, ?_, -10, ?_, ?_, ?_, rfl⟩ <;>
      norm_num [branchModel]
  · rintro _ ⟨u, hu, _, _, _, _, rfl⟩
    have hm : (-100 ≤ u ∧ u ≤ -100 + 10) ∨
        (-20 ≤ u ∧ u ≤ -10) := hu
    change u ≤ -10
    rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

theorem T4_exact_dead_band (x : ℝ) :
    (x - 1 ≤ 5 ∧ 5 < x + 1) ↔ 4 < x ∧ x ≤ 6 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

theorem perfect_identity_certified
    (Ω : Set ℝ) (L H : ℝ → ℝ) (τ η : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H id τ η 0 := by
  rw [certified_iff]
  constructor
  · intro u _ v hv hc
    change |u - v| ≤ 2 * 0 at hc
    obtain ⟨h₁, h₂⟩ := abs_le.mp hc
    have he : u = v := by linarith
    subst u
    exact le_trans hv.2 (by linarith)
  · intro u _ v _ hc hl
    change |u - v| ≤ 2 * 0 at hc
    obtain ⟨h₁, h₂⟩ := abs_le.mp hc
    have he : u = v := by linarith
    subst u
    constructor
    · intro hp
      linarith
    · intro _
      exact hl

theorem T4_certified :
    Certified intervalModel
      (fun x => x - 1) (fun x => x + 1) id 5 2 0 := by
  exact perfect_identity_certified _ _ _ _ _ (by norm_num)

theorem T5_certified :
    Certified openModel id id id 0 1 (1 / 2) := by
  rw [certified_iff]
  constructor
  · intro u _ v hv hc
    have hs : v ≤ 0 - 1 := hv.2
    change |u - v| ≤ 2 * (1 / 2) at hc
    obtain ⟨_, hd⟩ := abs_le.mp hc
    change u ≤ 0
    linarith
  · intro u hu v _ hc hl
    change |u - v| ≤ 2 * (1 / 2) at hc
    change v ≤ 0 at hl
    obtain ⟨_, hd⟩ := abs_le.mp hc
    have hm : (-2 ≤ u ∧ u < 1) ∨ u = 3 := by
      exact hu
    change (0 < (1 : ℝ) → u < 0 + 1) ∧
      ((1 : ℝ) = 0 → u ≤ 0)
    rcases hm with ⟨_, h1⟩ | h3
    · constructor <;> intro hh <;> linarith
    · exfalso
      linarith

theorem T5_nonattained :
    (1 : ℝ) ∉ Bvals openModel id id 0 (1 / 2) := by
  have hh :=
    ((certified_iff_values openModel id id id 0 1 (1 / 2)
      (by norm_num)).mp T5_certified).2.2 (by norm_num)
  simpa using hh

theorem T5_lub :
    IsLUB (Bvals openModel id id 0 (1 / 2)) (1 : ℝ) := by
  constructor
  · intro z hz
    have hh :=
      ((certified_iff_values openModel id id id 0 1 (1 / 2)
        (by norm_num)).mp T5_certified).2.1 z hz
    linarith
  · intro b hb
    by_contra! h
    let z := max 0 ((b + 1) / 2)
    have hz₀ : 0 ≤ z := le_max_left _ _
    have hz₁ : z < 1 := by
      dsimp [z]
      exact max_lt (by norm_num) (by linarith)
    have hzb : b < z := by
      have hh : (b + 1) / 2 ≤ z := le_max_right _ _
      linarith
    have hm : z ∈ Bvals openModel id id 0 (1 / 2) := by
      refine ⟨z, Or.inl ⟨by linarith, hz₁⟩,
        0, ?_, ?_, ?_, rfl⟩
      · exact Or.inl ⟨by norm_num, by norm_num⟩
      · change |z - 0| ≤ 2 * (1 / 2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · norm_num
    exact (not_le_of_gt hzb) (hb hm)

theorem T5_both_classes :
    (Safe openModel id 0 1).Nonempty ∧
    (Viol openModel id 0 1).Nonempty := by
  constructor
  · refine ⟨-2, ?_, ?_⟩
    · exact Or.inl ⟨le_rfl, by norm_num⟩
    · norm_num
  · refine ⟨3, ?_, ?_⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨by norm_num, by norm_num⟩

end Examples

/-! ## 4. Relaxed intersections and reserve -/

section Relaxation

variable {E I : Type*}

def failures (s : Finset I) (Θ : I → Set E) (x : E) :
    Finset I :=
  s.filter fun i => x ∉ Θ i

def qRelax (P : Set E) (s : Finset I)
    (Θ : I → Set E) (q : ℕ) : Set E :=
  {x ∈ P | (failures s Θ x).card ≤ q}

def updated (P : Set E) (s : Finset I)
    (Θ : I → Set E) (q : ℕ) (T : Set E) : Set E :=
  {x ∈ P |
    (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ q}

theorem inserted_constraint
    (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) {j : I} (hj : j ∉ s) :
    qRelax P (insert j s) Θ q = updated P s Θ q (Θ j) := by
  ext x
  change (x ∈ P ∧ (failures (insert j s) Θ x).card ≤ q) ↔
    (x ∈ P ∧
      (failures s Θ x).card + (if x ∈ Θ j then 0 else 1) ≤ q)
  by_cases hx : x ∈ Θ j
  · have he : failures (insert j s) Θ x = failures s Θ x := by
      ext i
      simp only [failures, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hn⟩
        rcases hi with hi | hi
        · subst i
          exact (hn hx).elim
        · exact ⟨hi, hn⟩
      · rintro ⟨hi, hn⟩
        exact ⟨Or.inr hi, hn⟩
    rw [he]
    simp [hx]
  · have he :
        failures (insert j s) Θ x = insert j (failures s Θ x) := by
      ext i
      simp only [failures, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hn⟩
        rcases hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr ⟨hi, hn⟩
      · rintro (hi | ⟨hi, hn⟩)
        · subst i
          exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hi, hn⟩
    have hj' : j ∉ failures s Θ x := by
      intro hm
      exact hj (Finset.mem_filter.mp hm).1
    rw [he, Finset.card_insert_of_notMem hj']
    simp [hx]

theorem reserve_update
    (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) (T : Set E) :
    updated P s Θ (q + 1) T =
      qRelax P s Θ q ∪ (qRelax P s Θ (q + 1) ∩ T) := by
  ext x
  change
    (x ∈ P ∧
      (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ q + 1) ↔
    (x ∈ P ∧ (failures s Θ x).card ≤ q) ∨
      ((x ∈ P ∧ (failures s Θ x).card ≤ q + 1) ∧ x ∈ T)
  constructor
  · rintro ⟨hp, hd⟩
    split at hd
    · rename_i hx
      exact Or.inr ⟨⟨hp, by omega⟩, hx⟩
    · exact Or.inl ⟨hp, by omega⟩
  · rintro (⟨hp, hd⟩ | ⟨⟨hp, hd⟩, hx⟩)
    · refine ⟨hp, ?_⟩
      split <;> omega
    · refine ⟨hp, ?_⟩
      split
      · omega
      · rename_i hn
        exact (hn hx).elim

theorem reserve_subset
    (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) (T : Set E) :
    qRelax P s Θ q ⊆ updated P s Θ (q + 1) T := by
  rw [reserve_update]
  exact Set.subset_union_left

theorem reserve_block
    (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) (L H : E → ℝ) (τ : ℝ)
    (hLH : ∀ x ∈ P, L x ≤ H x)
    (hr : (qRelax P s Θ q).Nonempty) :
    (∀ T : Set E, ¬ ∀ x ∈ updated P s Θ (q + 1) T, H x ≤ τ) ∨
    (∀ T : Set E, ¬ ∀ x ∈ updated P s Θ (q + 1) T, τ < L x) := by
  obtain ⟨w, hw⟩ := hr
  by_cases h : τ < H w
  · left
    intro T hs
    have hmem := reserve_subset P s Θ q T hw
    exact (not_lt_of_ge (hs w hmem)) h
  · right
    intro T hv
    have hmem := reserve_subset P s Θ q T hw
    have hle : L w ≤ τ :=
      (hLH w hw.1).trans (le_of_not_gt h)
    exact (not_lt_of_ge hle) (hv w hmem)

theorem reserve_blocks_bilateral
    {Y : Type*}
    (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) (L H : E → ℝ) (τ η : ℝ)
    (hLH : ∀ x ∈ P, L x ≤ H x)
    (hr : (qRelax P s Θ q).Nonempty)
    (hs : (Safe (qRelax P s Θ (q + 1)) H τ η).Nonempty)
    (hv : (Viol (qRelax P s Θ (q + 1)) L τ η).Nonempty)
    (T : Y → Set E)
    (hreal : ∀ x ∈ qRelax P s Θ (q + 1), ∃ y, x ∈ T y) :
    ¬ (
      (∀ v ∈ Safe (qRelax P s Θ (q + 1)) H τ η,
        ∀ y, v ∈ T y →
          ∀ x ∈ updated P s Θ (q + 1) (T y), H x ≤ τ) ∧
      (∀ u ∈ Viol (qRelax P s Θ (q + 1)) L τ η,
        ∀ y, u ∈ T y →
          ∀ x ∈ updated P s Θ (q + 1) (T y), τ < L x)) := by
  rintro ⟨gs, gv⟩
  rcases reserve_block P s Θ q L H τ hLH hr with bs | bv
  · obtain ⟨v, hvs⟩ := hs
    obtain ⟨y, hy⟩ := hreal v hvs.1
    exact bs (T y) (gs v hvs y hy)
  · obtain ⟨u, huv⟩ := hv
    obtain ⟨y, hy⟩ := hreal u huv.1
    exact bv (T y) (gv u huv y hy)

theorem zero_budget_update
    (P : Set E) (s : Finset I) (Θ : I → Set E) (T : Set E) :
    updated P s Θ 0 T = qRelax P s Θ 0 ∩ T := by
  ext x
  change
    (x ∈ P ∧
      (failures s Θ x).card + (if x ∈ T then 0 else 1) ≤ 0) ↔
    ((x ∈ P ∧ (failures s Θ x).card ≤ 0) ∧ x ∈ T)
  constructor
  · rintro ⟨hp, hd⟩
    split at hd
    · rename_i hx
      exact ⟨⟨hp, by omega⟩, hx⟩
    · omega
  · rintro ⟨⟨hp, hd⟩, hx⟩
    refine ⟨hp, ?_⟩
    split
    · omega
    · rename_i hn
      exact (hn hx).elim

end Relaxation

/-! ## 5. Majority and metric estimates -/

section Majority

variable {E I : Type*}

theorem majority_capture
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} (hG : G ⊆ s) (hsize : q < G.card)
    {x : E} (hx : x ∈ qRelax P s Θ q) :
    ∃ i ∈ G, x ∈ Θ i := by
  by_contra! hn
  have hsub : G ⊆ failures s Θ x := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hG hi, hn i hi⟩
  have hc := Finset.card_le_card hsub
  exact (not_le_of_gt hsize) (hc.trans hx.2)

theorem majority_count
    {s G : Finset I} {q : ℕ}
    (hG : G ⊆ s) (hout : (s \ G).card ≤ q)
    (hM : 2 * q + 1 ≤ s.card) :
    q < G.card := by
  have hcard := Finset.card_sdiff_of_subset hG
  omega

theorem majority_pair
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} (hG : G ⊆ s) (hsize : 2 * q < G.card)
    {x y : E} (hx : x ∈ qRelax P s Θ q)
    (hy : y ∈ qRelax P s Θ q) :
    ∃ i ∈ G, x ∈ Θ i ∧ y ∈ Θ i := by
  by_contra! hn
  have hsub : G ⊆ failures s Θ x ∪ failures s Θ y := by
    intro i hi
    apply Finset.mem_union.mpr
    by_cases hxi : x ∈ Θ i
    · right
      exact Finset.mem_filter.mpr ⟨hG hi, hn i hi hxi⟩
    · left
      exact Finset.mem_filter.mpr ⟨hG hi, hxi⟩
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (failures s Θ x) (failures s Θ y)
  have hdx := hx.2
  have hdy := hy.2
  omega

variable [PseudoMetricSpace E]

theorem majority_cluster_diam
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} {δ : ℝ}
    (hG : G ⊆ s) (hout : (s \ G).card ≤ q)
    (hM : 2 * q + 1 ≤ s.card)
    (hd : ∀ i ∈ G, ∀ j ∈ G,
      ∀ x ∈ Θ i, ∀ y ∈ Θ j, dist x y ≤ δ) :
    ∀ x ∈ qRelax P s Θ q,
      ∀ y ∈ qRelax P s Θ q, dist x y ≤ δ := by
  intro x hx y hy
  have hs := majority_count hG hout hM
  obtain ⟨i, hi, hxi⟩ := majority_capture hG hs hx
  obtain ⟨j, hj, hyj⟩ := majority_capture hG hs hy
  exact hd i hi j hj x hxi y hyj

theorem majority_radius
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} {δ : ℝ} {c : E}
    (hG : G ⊆ s) (hsize : q < G.card)
    (hc : ∀ i ∈ G, c ∈ Θ i)
    (hd : ∀ i ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ i, dist x y ≤ δ) :
    ∀ x ∈ qRelax P s Θ q, dist x c ≤ δ := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := majority_capture hG hsize hx
  exact hd i hi x hxi c (hc i hi)

theorem majority_diameter_twice
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} {δ : ℝ} {c : E}
    (hG : G ⊆ s) (hsize : q < G.card)
    (hc : ∀ i ∈ G, c ∈ Θ i)
    (hd : ∀ i ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ i, dist x y ≤ δ) :
    ∀ x ∈ qRelax P s Θ q,
      ∀ y ∈ qRelax P s Θ q, dist x y ≤ 2 * δ := by
  intro x hx y hy
  have hx' := majority_radius hG hsize hc hd x hx
  have hy' := majority_radius hG hsize hc hd y hy
  have ht := dist_triangle x c y
  rw [dist_comm c y] at ht
  linarith

theorem majority_common_channel_diam
    {P : Set E} {s G : Finset I} {Θ : I → Set E}
    {q : ℕ} {δ : ℝ}
    (hG : G ⊆ s) (hsize : 2 * q < G.card)
    (hd : ∀ i ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ i, dist x y ≤ δ) :
    ∀ x ∈ qRelax P s Θ q,
      ∀ y ∈ qRelax P s Θ q, dist x y ≤ δ := by
  intro x hx y hy
  obtain ⟨i, hi, hxi, hyi⟩ := majority_pair hG hsize hx hy
  exact hd i hi x hxi y hyi

end Majority

/-! ## 6. Independent answers and residual budgets -/

section Residual

variable {I Y : Type*} [Fintype I]

def conflicts (U V : I → Set Y) : Finset I :=
  Finset.univ.filter fun i => ¬ ∃ z, z ∈ U i ∧ z ∈ V i

def rejected (U : I → Set Y) (y : I → Y) : Finset I :=
  Finset.univ.filter fun i => y i ∉ U i

def Compatible (U V : I → Set Y) (r t : ℕ) : Prop :=
  ∃ y : I → Y,
    (rejected U y).card ≤ r ∧
    (rejected V y).card ≤ t

theorem conflict_cover
    (U V : I → Set Y) (y : I → Y) :
    conflicts U V ⊆ rejected U y ∪ rejected V y := by
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2
  apply Finset.mem_union.mpr
  by_cases hu : y i ∈ U i
  · right
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ i,
      fun hv => hn ⟨y i, hu, hv⟩⟩
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩

theorem residual_necessary
    (U V : I → Set Y) (r t : ℕ)
    (h : Compatible U V r t) :
    (conflicts U V).card ≤ r + t := by
  obtain ⟨y, hu, hv⟩ := h
  exact (Finset.card_le_card (conflict_cover U V y)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hu hv))

omit [Fintype I] in
theorem partition_budget
    (C : Finset I) (r t : ℕ) (h : C.card ≤ r + t) :
    ∃ A : Finset I, A ⊆ C ∧ A.card ≤ r ∧ (C \ A).card ≤ t := by
  have hbuild :
      ∀ n : ℕ, n ≤ C.card →
        ∃ A : Finset I, A ⊆ C ∧ A.card = n := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨∅, Finset.empty_subset C, Finset.card_empty⟩
    | succ n ih =>
        intro hn
        obtain ⟨A, hA, hcard⟩ := ih (by omega)
        have hex : ∃ i ∈ C, i ∉ A := by
          by_contra hnone
          have hsub : C ⊆ A := by
            intro i hi
            by_contra hni
            exact hnone ⟨i, hi, hni⟩
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨i, hi, hni⟩ := hex
        refine ⟨insert i A, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with he | hm
          · subst j
            exact hi
          · exact hA hm
        · rw [Finset.card_insert_of_notMem hni, hcard]
  obtain ⟨A, hA, hcard⟩ :=
    hbuild (min r C.card) (min_le_right _ _)
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hcard]
    exact min_le_left _ _
  · rw [Finset.card_sdiff_of_subset hA, hcard]
    rcases le_total r C.card with hr | hr
    · rw [min_eq_left hr]
      omega
    · rw [min_eq_right hr]
      omega

theorem residual_sufficient
    (U V : I → Set Y) (r t : ℕ)
    (hu : ∀ i, (U i).Nonempty)
    (hv : ∀ i, (V i).Nonempty)
    (h : (conflicts U V).card ≤ r + t) :
    Compatible U V r t := by
  obtain ⟨A, _, har, hat⟩ := partition_budget (conflicts U V) r t h
  have hchoice :
      ∀ i, ∃ z : Y,
        (i ∉ A → z ∈ U i) ∧
        (i ∉ conflicts U V \ A → z ∈ V i) := by
    intro i
    by_cases ha : i ∈ A
    · obtain ⟨z, hz⟩ := hv i
      exact ⟨z, fun hn => (hn ha).elim, fun _ => hz⟩
    · by_cases hc : i ∈ conflicts U V
      · obtain ⟨z, hz⟩ := hu i
        have hd : i ∈ conflicts U V \ A :=
          Finset.mem_sdiff.mpr ⟨hc, ha⟩
        exact ⟨z, fun _ => hz, fun hn => (hn hd).elim⟩
      · have he : ∃ z, z ∈ U i ∧ z ∈ V i := by
          by_contra hn
          exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
        obtain ⟨z, hzu, hzv⟩ := he
        exact ⟨z, fun _ => hzu, fun _ => hzv⟩
  choose y hy using hchoice
  refine ⟨y, ?_, ?_⟩
  · have hsub : rejected U y ⊆ A := by
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 ((hy i).1 hn)
    exact (Finset.card_le_card hsub).trans har
  · have hsub : rejected V y ⊆ conflicts U V \ A := by
      intro i hi
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 ((hy i).2 hn)
    exact (Finset.card_le_card hsub).trans hat

theorem residual_conflict_iff
    (U V : I → Set Y) (r t : ℕ)
    (hu : ∀ i, (U i).Nonempty)
    (hv : ∀ i, (V i).Nonempty) :
    Compatible U V r t ↔ (conflicts U V).card ≤ r + t := by
  exact ⟨residual_necessary U V r t,
    residual_sufficient U V r t hu hv⟩

theorem residual_separation_iff
    (U V : I → Set Y) (r t : ℕ)
    (hu : ∀ i, (U i).Nonempty)
    (hv : ∀ i, (V i).Nonempty) :
    ¬ Compatible U V r t ↔ r + t + 1 ≤ (conflicts U V).card := by
  rw [residual_conflict_iff U V r t hu hv]
  omega

theorem residual_from_total_budget
    (U V : I → Set Y) (q du dv : ℕ)
    (hdu : du ≤ q) (hdv : dv ≤ q)
    (hu : ∀ i, (U i).Nonempty)
    (hv : ∀ i, (V i).Nonempty) :
    (∃ y : I → Y,
      du + (rejected U y).card ≤ q ∧
      dv + (rejected V y).card ≤ q) ↔
      (conflicts U V).card ≤ (q - du) + (q - dv) := by
  rw [← residual_conflict_iff U V (q - du) (q - dv) hu hv]
  constructor
  · rintro ⟨y, hyu, hyv⟩
    exact ⟨y, by omega, by omega⟩
  · rintro ⟨y, hyu, hyv⟩
    exact ⟨y, by omega, by omega⟩

theorem exact_majority_threshold (M q : ℕ) :
    (¬ Compatible
      (fun _ : Fin M => ({false} : Set Bool))
      (fun _ : Fin M => ({true} : Set Bool)) q q) ↔
      2 * q + 1 ≤ M := by
  have hu : ∀ _i : Fin M, ({false} : Set Bool).Nonempty :=
    fun _ => ⟨false, rfl⟩
  have hv : ∀ _i : Fin M, ({true} : Set Bool).Nonempty :=
    fun _ => ⟨true, rfl⟩
  rw [residual_separation_iff _ _ q q hu hv]
  have hc :
      conflicts
        (fun _ : Fin M => ({false} : Set Bool))
        (fun _ : Fin M => ({true} : Set Bool)) =
        Finset.univ := by
    ext i
    simp [conflicts]
  rw [hc, Finset.card_univ, Fintype.card_fin]
  omega

theorem tie_at_two_q (q : ℕ) :
    Compatible
      (fun _ : Fin (2 * q) => ({false} : Set Bool))
      (fun _ : Fin (2 * q) => ({true} : Set Bool)) q q := by
  by_contra h
  have hh := (exact_majority_threshold (2 * q) q).mp h
  omega

theorem separation_at_two_q_plus_one (q : ℕ) :
    ¬ Compatible
      (fun _ : Fin (2 * q + 1) => ({false} : Set Bool))
      (fun _ : Fin (2 * q + 1) => ({true} : Set Bool)) q q := by
  exact (exact_majority_threshold (2 * q + 1) q).mpr le_rfl

end Residual

/-! ## 7. Three-constraint examples -/

section ThreeConstraints

def triple (A B C : Set ℝ) : ℕ → Set ℝ :=
  fun i => if i = 0 then A else if i = 1 then B else C

def tripleRelax (A B C : Set ℝ) : Set ℝ :=
  qRelax Set.univ ({0, 1, 2} : Finset ℕ) (triple A B C) 1

theorem triple_formula (A B C : Set ℝ) (x : ℝ) :
    x ∈ tripleRelax A B C ↔
      (x ∈ A ∧ x ∈ B) ∨
      (x ∈ A ∧ x ∈ C) ∨
      (x ∈ B ∧ x ∈ C) := by
  let F := failures ({0, 1, 2} : Finset ℕ) (triple A B C) x
  have hmem (i : ℕ) :
      i ∈ F ↔
        (i = 0 ∨ i = 1 ∨ i = 2) ∧ x ∉ triple A B C i := by
    simp only [F, failures, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
  have h0 : 0 ∈ F ↔ x ∉ A := by
    rw [hmem]
    norm_num [triple]
  have h1 : 1 ∈ F ↔ x ∉ B := by
    rw [hmem]
    norm_num [triple]
  have h2 : 2 ∈ F ↔ x ∉ C := by
    rw [hmem]
    norm_num [triple]
  have hsmall (k : ℕ) (hk : ∀ i ∈ F, i = k) :
      F.card ≤ 1 := by
    have hsub : F ⊆ ({k} : Finset ℕ) := by
      intro i hi
      exact Finset.mem_singleton.mpr (hk i hi)
    simpa only [Finset.card_singleton] using
      Finset.card_le_card hsub
  change (x ∈ (Set.univ : Set ℝ) ∧ F.card ≤ 1) ↔ _
  constructor
  · rintro ⟨_, hf⟩
    have hpair (i j : ℕ)
        (hc : ({i, j} : Finset ℕ).card = 2)
        (hi : i ∈ F) (hj : j ∈ F) : False := by
      have hsub : ({i, j} : Finset ℕ) ⊆ F := by
        intro k hk
        rcases Finset.mem_insert.mp hk with hki | hkj
        · rw [hki]
          exact hi
        · have he : k = j := Finset.mem_singleton.mp hkj
          rw [he]
          exact hj
      have hle := (Finset.card_le_card hsub).trans hf
      rw [hc] at hle
      omega
    by_cases ha : x ∈ A
    · by_cases hb : x ∈ B
      · exact Or.inl ⟨ha, hb⟩
      · have hc : x ∈ C := by
          by_contra hn
          exact hpair 1 2 (by decide) (h1.mpr hb) (h2.mpr hn)
        exact Or.inr (Or.inl ⟨ha, hc⟩)
    · have hb : x ∈ B := by
        by_contra hn
        exact hpair 0 1 (by decide) (h0.mpr ha) (h1.mpr hn)
      have hc : x ∈ C := by
        by_contra hn
        exact hpair 0 2 (by decide) (h0.mpr ha) (h2.mpr hn)
      exact Or.inr (Or.inr ⟨hb, hc⟩)
  · intro h
    refine ⟨Set.mem_univ x, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · apply hsmall 2
      intro i hi
      rcases ((hmem i).mp hi).1 with he | he | he
      · subst i
        exact ((h0.mp hi) ha).elim
      · subst i
        exact ((h1.mp hi) hb).elim
      · exact he
    · apply hsmall 1
      intro i hi
      rcases ((hmem i).mp hi).1 with he | he | he
      · subst i
        exact ((h0.mp hi) ha).elim
      · exact he
      · subst i
        exact ((h2.mp hi) hc).elim
    · apply hsmall 0
      intro i hi
      rcases ((hmem i).mp hi).1 with he | he | he
      · exact he
      · subst i
        exact ((h1.mp hi) hb).elim
      · subst i
        exact ((h2.mp hi) hc).elim

theorem T6_weak_third :
    tripleRelax (Set.Icc 0 1) (Set.Icc 9 10) (Set.Icc 1 9) =
      ({1, 9} : Set ℝ) := by
  ext x
  rw [triple_formula]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ |
      ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ |
      ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩)
    · exfalso
      linarith
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

theorem T6_strong_third :
    tripleRelax (Set.Icc 0 1) (Set.Icc 9 10)
      (Set.Icc (1 / 5) (6 / 5)) =
      Set.Icc (1 / 5) 1 := by
  ext x
  rw [triple_formula]
  simp only [Set.mem_Icc]
  constructor
  · rintro (⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ |
      ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ |
      ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩) <;>
      constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact Or.inr (Or.inl
      ⟨⟨by linarith, h₂⟩, ⟨h₁, by linarith⟩⟩)

theorem T6_twice_radius (δ : ℝ) (hδ : 0 ≤ δ) :
    tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ)
      (Set.Icc (-δ) δ) = Set.Icc (-δ) δ := by
  ext x
  rw [triple_formula]
  simp only [Set.mem_Icc]
  constructor
  · rintro (⟨⟨hl, hu⟩, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact ⟨hl, hu.trans hδ⟩
    · exact h
    · exact h
  · rintro ⟨h₁, h₂⟩
    rcases le_total x 0 with hx | hx
    · exact Or.inr (Or.inl ⟨⟨h₁, hx⟩, ⟨h₁, h₂⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨hx, h₂⟩, ⟨h₁, h₂⟩⟩)

theorem T6_radius_sharp (δ : ℝ) (hδ : 0 < δ) :
    ∃ x ∈ tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ)
        (Set.Icc (-δ) δ),
      ∃ y ∈ tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ)
        (Set.Icc (-δ) δ),
        |x - y| = 2 * δ ∧ δ < |x - y| := by
  rw [T6_twice_radius δ hδ.le]
  refine ⟨-δ, ⟨le_rfl, by linarith⟩,
    δ, ⟨by linarith, le_rfl⟩, ?_, ?_⟩
  · rw [abs_of_nonpos (by linarith : -δ - δ ≤ 0)]
    ring
  · rw [abs_of_nonpos (by linarith : -δ - δ ≤ 0)]
    linarith

end ThreeConstraints

/-! ## 8. Rational affine inequalities -/

namespace Polyhedral

variable {D : Type*} [Fintype D]

structure Row (D : Type*) where
  a : D → ℚ
  b : ℚ
  strict : Prop

def Row.value (r : Row D) (x : D → ℝ) : ℝ :=
  (∑ j : D, (r.a j : ℝ) * x j) + (r.b : ℝ)

def Row.Holds (r : Row D) (x : D → ℝ) : Prop :=
  r.value x ≤ 0 ∧ (r.strict → r.value x < 0)

def Feasible (S : Finset (Row D)) : Prop :=
  ∃ x : D → ℝ, ∀ r ∈ S, r.Holds x

def DualCertificate (S : Finset (Row D)) : Prop :=
  ∃ w : Row D → ℚ,
    (∀ r ∈ S, 0 ≤ w r) ∧
    (∀ j : D, ∑ r ∈ S, w r * r.a j = 0) ∧
    (0 < ∑ r ∈ S, w r * r.b ∨
      (0 ≤ ∑ r ∈ S, w r * r.b ∧
        ∃ r ∈ S, r.strict ∧ 0 < w r))

theorem weighted_identity
    (S : Finset (Row D)) (w : Row D → ℚ)
    (x : D → ℝ)
    (ha : ∀ j : D, ∑ r ∈ S, w r * r.a j = 0) :
    (∑ r ∈ S, (w r : ℝ) * r.value x) =
      ((∑ r ∈ S, w r * r.b : ℚ) : ℝ) := by
  have ha' : ∀ j : D,
      ∑ r ∈ S, (w r : ℝ) * (r.a j : ℝ) = 0 := by
    intro j
    exact_mod_cast ha j
  have hzero :
      (∑ r ∈ S, ∑ j : D,
        (w r : ℝ) * ((r.a j : ℝ) * x j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ha' j, zero_mul]
  simp only [Row.value, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [hzero, zero_add]
  change (∑ r ∈ S, (w r : ℝ) * (r.b : ℝ)) =
    (Rat.castHom ℝ) (∑ r ∈ S, w r * r.b)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact (map_mul (Rat.castHom ℝ) (w r) (r.b)).symm

theorem dual_sound
    (S : Finset (Row D)) :
    DualCertificate S → ¬ Feasible S := by
  rintro ⟨w, hw, ha, hb⟩ ⟨x, hx⟩
  have hid := weighted_identity S w x ha
  have hterm : ∀ r ∈ S, (w r : ℝ) * r.value x ≤ 0 := by
    intro r hr
    have hw' : 0 ≤ (w r : ℝ) := by exact_mod_cast hw r hr
    exact mul_nonpos_of_nonneg_of_nonpos hw' (hx r hr).1
  rcases hb with hp | ⟨hn, r, hr, hs, hwpos⟩
  · have hsum :
        (∑ r ∈ S, (w r : ℝ) * r.value x) ≤ 0 :=
      Finset.sum_nonpos hterm
    have hp' : 0 < ((∑ r ∈ S, w r * r.b : ℚ) : ℝ) := by
      exact_mod_cast hp
    linarith
  · have hw' : 0 < (w r : ℝ) := by exact_mod_cast hwpos
    have hneg : (w r : ℝ) * r.value x < 0 :=
      mul_neg_of_pos_of_neg hw' ((hx r hr).2 hs)
    have hsum :
        (∑ r ∈ S, (w r : ℝ) * r.value x) <
          ∑ _r ∈ S, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact hterm
      · exact ⟨r, hr, hneg⟩
    simp only [Finset.sum_const_zero] at hsum
    have hn' : 0 ≤ ((∑ r ∈ S, w r * r.b : ℚ) : ℝ) := by
      exact_mod_cast hn
    linarith

/-!
The external completeness obligation is the rational
alternative for finite systems of mixed affine inequalities.
-/

structure RationalAlternative (D : Type*) [Fintype D] : Prop where
  complete :
    ∀ S : Finset (Row D), ¬ Feasible S → DualCertificate S

theorem alternative_iff
    (F : RationalAlternative D) (S : Finset (Row D)) :
    ¬ Feasible S ↔ DualCertificate S := by
  exact ⟨F.complete S, dual_sound S⟩

/-! ## 9. Closed and strict affine bounds -/

def opposite (f : Row D) (p : Prop) : Row D where
  a := fun j => -f.a j
  b := -f.b
  strict := ¬ p

theorem opposite_value
    (f : Row D) (p : Prop) (x : D → ℝ) :
    (opposite f p).value x = -f.value x := by
  simp only [Row.value, opposite, Rat.cast_neg,
    neg_mul, Finset.sum_neg_distrib]
  ring

def Bound (p : Prop) (z : ℝ) : Prop :=
  z ≤ 0 ∧ (p → z < 0)

theorem opposite_iff
    (f : Row D) (p : Prop) (x : D → ℝ) :
    (opposite f p).Holds x ↔ ¬ Bound p (f.value x) := by
  unfold Row.Holds
  rw [opposite_value]
  change (-f.value x ≤ 0 ∧ (¬ p → -f.value x < 0)) ↔
    ¬ (f.value x ≤ 0 ∧ (p → f.value x < 0))
  constructor
  · rintro ⟨hn, hs⟩ ⟨hle, hlt⟩
    by_cases hp : p
    · linarith [hlt hp]
    · linarith [hs hp]
  · intro h
    constructor
    · by_contra! hn
      exact h ⟨by linarith, fun _ => by linarith⟩
    · intro hnp
      by_contra! hn
      exact h ⟨by linarith, fun hp => (hnp hp).elim⟩

def ValidBound (S : Finset (Row D)) (f : Row D) (p : Prop) : Prop :=
  ∀ x : D → ℝ, (∀ r ∈ S, r.Holds x) → Bound p (f.value x)

theorem valid_bound_iff_infeasible
    (S : Finset (Row D)) (f : Row D) (p : Prop) :
    ValidBound S f p ↔ ¬ Feasible (insert (opposite f p) S) := by
  constructor
  · intro h
    rintro ⟨x, hx⟩
    have ho := hx (opposite f p) (Finset.mem_insert_self _ _)
    have hs : ∀ r ∈ S, r.Holds x :=
      fun r hr => hx r (Finset.mem_insert.mpr (Or.inr hr))
    exact (opposite_iff f p x).mp ho (h x hs)
  · intro hn x hx
    by_contra hb
    apply hn
    refine ⟨x, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with he | hm
    · subst r
      exact (opposite_iff f p x).mpr hb
    · exact hx r hm

theorem affine_certificate_iff
    (F : RationalAlternative D)
    (S : Finset (Row D)) (f : Row D) (p : Prop) :
    ValidBound S f p ↔
      DualCertificate (insert (opposite f p) S) := by
  rw [valid_bound_iff_infeasible]
  exact alternative_iff F _

/-! ## 10. Finite unions of affine optimization problems -/

variable {K : Type*}

def UnionValues
    (S : K → Finset (Row D)) (f : K → Row D) : Set ℝ :=
  {z | ∃ k : K, ∃ x : D → ℝ,
    (∀ r ∈ S k, r.Holds x) ∧ (f k).value x = z}

theorem union_bound_iff
    (S : K → Finset (Row D)) (f : K → Row D) (p : Prop) :
    (∀ z ∈ UnionValues S f, Bound p z) ↔
      ∀ k : K, ValidBound (S k) (f k) p := by
  constructor
  · intro h k x hx
    exact h ((f k).value x) ⟨k, x, hx, rfl⟩
  · intro h
    rintro _ ⟨k, x, hx, rfl⟩
    exact h k x hx

theorem union_certificate_iff
    (F : RationalAlternative D)
    (S : K → Finset (Row D)) (f : K → Row D) (p : Prop) :
    (∀ z ∈ UnionValues S f, Bound p z) ↔
      ∀ k : K, DualCertificate (insert (opposite (f k) p) (S k)) := by
  rw [union_bound_iff]
  exact forall_congr' fun k => affine_certificate_iff F (S k) (f k) p

end Polyhedral

/-! ## 11. Interface between threshold values and affine systems -/

section Reduction

open Polyhedral

variable {E D K : Type*} [Fintype D] [Fintype K]

def shifted (S : Set ℝ) (t : ℝ) : Set ℝ :=
  {z | ∃ a ∈ S, a - t = z}

structure AffineRepresentation
    (D K : Type*) [Fintype D] [Fintype K]
    (A B : Set ℝ) (τ η : ℝ) where
  SA : K → Finset (Row D)
  SB : K → Finset (Row D)
  fA : K → Row D
  fB : K → Row D
  exactA : UnionValues SA fA = shifted A τ
  exactB : UnionValues SB fB = shifted B (τ + η)

theorem shifted_bound_iff
    (S : Set ℝ) (t : ℝ) (p : Prop) :
    (∀ z ∈ shifted S t, Bound p z) ↔
      (∀ a ∈ S, a ≤ t) ∧ (p → t ∉ S) := by
  constructor
  · intro h
    constructor
    · intro a ha
      have hh := h (a - t) ⟨a, ha, rfl⟩
      linarith [hh.1]
    · intro hp ht
      have hh := h (t - t) ⟨t, ht, rfl⟩
      have hn := hh.2 hp
      linarith
  · rintro ⟨hu, hn⟩ _ ⟨a, ha, rfl⟩
    have hle := hu a ha
    constructor
    · linarith
    · intro hp
      have hne : a ≠ t := by
        intro he
        exact hn hp (he ▸ ha)
      have hlt := lt_of_le_of_ne hle hne
      linarith

theorem certified_iff_shifted
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H h τ η ε ↔
      (∀ z ∈ shifted (Avals Ω H h τ η ε) τ, Bound False z) ∧
      (∀ z ∈ shifted (Bvals Ω L h τ ε) (τ + η),
        Bound (0 < η) z) := by
  rw [shifted_bound_iff, shifted_bound_iff]
  simpa using certified_iff_values Ω L H h τ η ε hη

theorem polyhedral_certificate_iff
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η)
    (F : RationalAlternative D)
    (R : AffineRepresentation D K
      (Avals Ω H h τ η ε) (Bvals Ω L h τ ε) τ η) :
    Certified Ω L H h τ η ε ↔
      (∀ k : K, DualCertificate
        (insert (opposite (R.fA k) False) (R.SA k))) ∧
      (∀ k : K, DualCertificate
        (insert (opposite (R.fB k) (0 < η)) (R.SB k))) := by
  rw [certified_iff_shifted Ω L H h τ η ε hη]
  rw [← R.exactA, ← R.exactB]
  exact and_congr
    (union_certificate_iff F R.SA R.fA False)
    (union_certificate_iff F R.SB R.fB (0 < η))

theorem polyhedral_certificate_sound
    (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η)
    (R : AffineRepresentation D K
      (Avals Ω H h τ η ε) (Bvals Ω L h τ ε) τ η)
    (ha : ∀ k : K, DualCertificate
      (insert (opposite (R.fA k) False) (R.SA k)))
    (hb : ∀ k : K, DualCertificate
      (insert (opposite (R.fB k) (0 < η)) (R.SB k))) :
    Certified Ω L H h τ η ε := by
  rw [certified_iff_shifted Ω L H h τ η ε hη]
  rw [← R.exactA, ← R.exactB]
  constructor
  · apply (union_bound_iff R.SA R.fA False).mpr
    intro k
    apply (valid_bound_iff_infeasible _ _ _).mpr
    exact dual_sound _ (ha k)
  · apply (union_bound_iff R.SB R.fB (0 < η)).mpr
    intro k
    apply (valid_bound_iff_infeasible _ _ _).mpr
    exact dual_sound _ (hb k)

end Reduction

end PolyhedralThresholdCert.Core

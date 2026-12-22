module

public import PolyhedralThresholdCert.Defs
public import PolyhedralThresholdCert.Core

@[expose] public section

namespace PolyhedralThresholdCert

open scoped BigOperators Classical

theorem certified_iff_and_dead_band {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) :
    (Certified Ω L H h τ η ε ↔
      (∀ u ∈ Ω, ∀ v ∈ Safe Ω H τ η, |h u - h v| ≤ 2 * ε → H u ≤ τ) ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, |h u - h v| ≤ 2 * ε → L v ≤ τ →
        (0 < η → L u < τ + η) ∧ (η = 0 → L u ≤ τ))) ∧
    (∀ θ ∈ Ω, L θ ≤ τ → τ < H θ → ∀ y : ℝ, |y - h θ| ≤ ε →
      (¬ ∀ x ∈ Fiber Ω h ε y, H x ≤ τ) ∧ (¬ ∀ x ∈ Fiber Ω h ε y, τ < L x)) :=
  ⟨Core.certified_iff Ω L H h τ η ε,
   fun _ hθ hL hH _ hy => Core.dead_band Ω L H h τ ε hθ hL hH hy⟩

theorem certified_iff_ereal_sup {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ)
    (hη : 0 ≤ η) :
    Certified Ω L H h τ η ε ↔
      esup (Avals Ω H h τ η ε) ≤ (τ : EReal) ∧
      esup (Bvals Ω L h τ ε) ≤ ((τ + η : ℝ) : EReal) ∧
      (0 < η → τ + η ∉ Bvals Ω L h τ ε) :=
  Core.certified_iff_esup Ω L H h τ η ε hη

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
          ∀ x ∈ updated P s Θ (q + 1) (T y), τ < L x)) :=
  Core.reserve_blocks_bilateral P s Θ q L H τ η hLH hr hs hv T hreal

theorem majority_diameter_and_exact_2q_plus_1 {E I : Type*} [PseudoMetricSpace E]
    (P : Set E) (s G : Finset I) (Θ : I → Set E) (q M : ℕ) (δ : ℝ)
    (hG : G ⊆ s) (hout : (s \ G).card ≤ q) (hCard : 2 * q + 1 ≤ s.card)
    (hd : ∀ i ∈ G, ∀ j ∈ G, ∀ x ∈ Θ i, ∀ y ∈ Θ j, dist x y ≤ δ) :
    (∀ x ∈ qRelax P s Θ q, ∀ y ∈ qRelax P s Θ q, dist x y ≤ δ) ∧
    ((¬ Compatible (fun _ : Fin M => ({false} : Set Bool))
        (fun _ : Fin M => ({true} : Set Bool)) q q) ↔ 2 * q + 1 ≤ M) :=
  ⟨Core.majority_cluster_diam hG hout hCard hd,
   Core.exact_majority_threshold M q⟩

theorem farkas_dual_certificate_soundness {D : Type*} [Fintype D] (m : ℕ)
    (a : Fin m → D → ℚ) (b : Fin m → ℚ) (strict : Fin m → Prop)
    (w : Fin m → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ j : D, ∑ i : Fin m, w i * a i j = 0)
    (hpos : 0 < ∑ i : Fin m, w i * b i ∨
      (0 ≤ ∑ i : Fin m, w i * b i ∧ ∃ i : Fin m, strict i ∧ 0 < w i)) :
    ¬ ∃ x : D → ℝ, ∀ i : Fin m,
      ((∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ) ≤ 0) ∧
      (strict i → (∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ) < 0) := by
  rintro ⟨x, hx⟩
  have hid : (∑ i : Fin m, (w i : ℝ) * ((∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ))) =
      ((∑ i : Fin m, w i * b i : ℚ) : ℝ) := by
    have hzero' : ∀ j : D, ∑ i : Fin m, (w i : ℝ) * (a i j : ℝ) = 0 := by
      intro j; exact_mod_cast hzero j
    have hsum0 : (∑ i : Fin m, ∑ j : D, (w i : ℝ) * ((a i j : ℝ) * x j)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hzero' j, zero_mul]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum0, zero_add]
    push_cast
    rfl
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (w i : ℝ) * ((∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ)) ≤ 0 := by
    intro i _
    have hwi : 0 ≤ (w i : ℝ) := by exact_mod_cast hw i
    exact mul_nonpos_of_nonneg_of_nonpos hwi (hx i).1
  rcases hpos with hp | ⟨hn, i, hsi, hwi_pos⟩
  · have hle := Finset.sum_nonpos hterm
    have hp' : 0 < ((∑ i : Fin m, w i * b i : ℚ) : ℝ) := by exact_mod_cast hp
    linarith
  · have hwi' : 0 < (w i : ℝ) := by exact_mod_cast hwi_pos
    have hneg : (w i : ℝ) * ((∑ j : D, (a i j : ℝ) * x j) + (b i : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hwi' ((hx i).2 hsi)
    have hlt : (∑ k : Fin m, (w k : ℝ) * ((∑ j : D, (a k j : ℝ) * x j) + (b k : ℝ))) <
        ∑ _k : Fin m, (0 : ℝ) :=
      Finset.sum_lt_sum hterm ⟨i, Finset.mem_univ i, hneg⟩
    simp only [Finset.sum_const_zero] at hlt
    have hn' : 0 ≤ ((∑ k : Fin m, w k * b k : ℚ) : ℝ) := by exact_mod_cast hn
    linarith

end PolyhedralThresholdCert

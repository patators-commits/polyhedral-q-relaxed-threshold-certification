module

public import PolyhedralThresholdCert.Defs
public import PolyhedralThresholdCert.Core

@[expose] public section

namespace PolyhedralThresholdCert

open scoped BigOperators Classical

/-! ### 1. Unconditional Rational Motzkin Transposition via Fourier–Motzkin Elimination -/

private lemma fourier_motzkin_zero {I : Type u} [Fintype I]
    (a : I → Fin 0 → ℚ) (b : I → ℚ) (strict : I → Prop) :
    (∃ x : Fin 0 → ℝ, ∀ i : I,
      ((∑ j : Fin 0, (a i j : ℝ) * x j) + (b i : ℝ) ≤ 0) ∧
      (strict i → (∑ j : Fin 0, (a i j : ℝ) * x j) + (b i : ℝ) < 0)) ∨
    (∃ w : I → ℚ,
      (∀ i : I, 0 ≤ w i) ∧
      (∀ j : Fin 0, ∑ i : I, w i * a i j = 0) ∧
      (0 < ∑ i : I, w i * b i ∨
        (0 ≤ ∑ i : I, w i * b i ∧ ∃ i : I, strict i ∧ 0 < w i))) := by
  by_cases hbad : ∃ i : I, 0 < b i ∨ (0 ≤ b i ∧ strict i)
  · right
    obtain ⟨i₀, hi₀⟩ := hbad
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀ <;> simp [h]
    · intro j
      exact Fin.elim0 j
    · have hsum : (∑ i : I, (if i = i₀ then (1 : ℚ) else 0) * b i) = b i₀ := by simp
      rw [hsum]
      rcases hi₀ with hpos | ⟨hnn, hst⟩
      · exact Or.inl hpos
      · exact Or.inr ⟨hnn, i₀, hst, by simp⟩
  · left
    refine ⟨Fin.elim0, fun i => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have hnot : ¬ (0 < b i ∨ (0 ≤ b i ∧ strict i)) := fun h => hbad ⟨i, h⟩
    have hle : b i ≤ 0 := by
      by_contra hgt
      exact hnot (Or.inl (lt_of_not_ge hgt))
    refine ⟨by exact_mod_cast hle, fun hst => ?_⟩
    have hlt : b i < 0 := by
      apply lt_of_le_of_ne hle
      intro heq
      exact hnot (Or.inr ⟨heq.ge, hst⟩)
    exact_mod_cast hlt

private lemma fourier_motzkin_step (n : ℕ)
    (ih : ∀ {J : Type u} [Fintype J] (a' : J → Fin n → ℚ) (b' : J → ℚ) (st' : J → Prop),
      (∃ x : Fin n → ℝ, ∀ idx : J,
        ((∑ j : Fin n, (a' idx j : ℝ) * x j) + (b' idx : ℝ) ≤ 0) ∧
        (st' idx → (∑ j : Fin n, (a' idx j : ℝ) * x j) + (b' idx : ℝ) < 0)) ∨
      (∃ W : J → ℚ,
        (∀ idx : J, 0 ≤ W idx) ∧
        (∀ j : Fin n, ∑ idx : J, W idx * a' idx j = 0) ∧
        (0 < ∑ idx : J, W idx * b' idx ∨
          (0 ≤ ∑ idx : J, W idx * b' idx ∧ ∃ idx : J, st' idx ∧ 0 < W idx))))
    {I : Type u} [Fintype I]
    (a : I → Fin (n + 1) → ℚ) (b : I → ℚ) (strict : I → Prop) :
    (∃ x : Fin (n + 1) → ℝ, ∀ i : I,
      ((∑ j : Fin (n + 1), (a i j : ℝ) * x j) + (b i : ℝ) ≤ 0) ∧
      (strict i → (∑ j : Fin (n + 1), (a i j : ℝ) * x j) + (b i : ℝ) < 0)) ∨
    (∃ w : I → ℚ,
      (∀ i : I, 0 ≤ w i) ∧
      (∀ j : Fin (n + 1), ∑ i : I, w i * a i j = 0) ∧
      (0 < ∑ i : I, w i * b i ∨
        (0 ≤ ∑ i : I, w i * b i ∧ ∃ i : I, strict i ∧ 0 < w i))) := by
  let validIdx : I ⊕ (I × I) → Prop
    | .inl i => a i 0 = 0
    | .inr pq => 0 < a pq.1 0 ∧ a pq.2 0 < 0
  let a' : I ⊕ (I × I) → Fin n → ℚ
    | .inl i => if a i 0 = 0 then fun j => a i j.succ else 0
    | .inr pq =>
        if 0 < a pq.1 0 ∧ a pq.2 0 < 0 then
          fun j => (-a pq.2 0) * a pq.1 j.succ + (a pq.1 0) * a pq.2 j.succ
        else 0
  let b' : I ⊕ (I × I) → ℚ
    | .inl i => if a i 0 = 0 then b i else -1
    | .inr pq =>
        if 0 < a pq.1 0 ∧ a pq.2 0 < 0 then
          (-a pq.2 0) * b pq.1 + (a pq.1 0) * b pq.2
        else -1
  let strict' : I ⊕ (I × I) → Prop
    | .inl i => a i 0 = 0 ∧ strict i
    | .inr pq => (0 < a pq.1 0 ∧ a pq.2 0 < 0) ∧ (strict pq.1 ∨ strict pq.2)
  rcases ih a' b' strict' with ⟨x', hx'⟩ | ⟨W, hW_nn, hW_zero, hW_pos⟩
  · left
    let L : I → ℝ := fun i => (∑ j : Fin n, (a i j.succ : ℝ) * x' j) + (b i : ℝ)
    have hzero_row : ∀ i : I, a i 0 = 0 → L i ≤ 0 ∧ (strict i → L i < 0) := by
      intro i hz
      have h := hx' (.inl i)
      dsimp [a', b', strict'] at h
      simp only [hz, ↓reduceIte] at h
      exact ⟨h.1, fun hs => h.2 ⟨trivial, hs⟩⟩
    have hpair_row : ∀ p q : I, 0 < a p 0 → a q 0 < 0 →
        ((-a q 0 : ℝ) * L p + (a p 0 : ℝ) * L q ≤ 0) ∧
        ((strict p ∨ strict q) → (-a q 0 : ℝ) * L p + (a p 0 : ℝ) * L q < 0) := by
      intro p q hp hq
      have h := hx' (.inr (p, q))
      dsimp [a', b', strict'] at h
      simp only [hp, hq, and_self, ↓reduceIte] at h
      have hid :
          (∑ j : Fin n, (((-a q 0) * a p j.succ + a p 0 * a q j.succ : ℚ) : ℝ) * x' j) +
            (((-a q 0) * b p + a p 0 * b q : ℚ) : ℝ) =
          (-a q 0 : ℝ) * L p + (a p 0 : ℝ) * L q := by
        dsimp [L]
        push_cast
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring
      rw [hid] at h
      exact ⟨h.1, fun hs => h.2 ⟨trivial, hs⟩⟩
    let Pos : Finset I := Finset.univ.filter (fun p => 0 < a p 0)
    let Neg : Finset I := Finset.univ.filter (fun q => a q 0 < 0)
    let ub : I → ℝ := fun p => -L p / (a p 0 : ℝ)
    let lb : I → ℝ := fun q => L q / (-a q 0 : ℝ)
    have hlb_le_ub : ∀ p ∈ Pos, ∀ q ∈ Neg,
        lb q ≤ ub p ∧ ((strict p ∨ strict q) → lb q < ub p) := by
      intro p hp q hq
      have hp0 : 0 < a p 0 := (Finset.mem_filter.mp hp).2
      have hq0 : a q 0 < 0 := (Finset.mem_filter.mp hq).2
      have hpR : (0 : ℝ) < (a p 0 : ℝ) := by exact_mod_cast hp0
      have hqR : (0 : ℝ) < -(a q 0 : ℝ) := by
        have : (a q 0 : ℝ) < 0 := by exact_mod_cast hq0
        linarith
      have hpr := hpair_row p q hp0 hq0
      refine ⟨?_, ?_⟩
      · dsimp [lb, ub]
        rw [div_le_div_iff₀ hqR hpR]
        linarith [hpr.1]
      · intro hs
        dsimp [lb, ub]
        rw [div_lt_div_iff₀ hqR hpR]
        linarith [hpr.2 hs]
    have hex_x0 : ∃ x₀ : ℝ,
        (∀ p ∈ Pos, x₀ ≤ ub p ∧ (strict p → x₀ < ub p)) ∧
        (∀ q ∈ Neg, lb q ≤ x₀ ∧ (strict q → lb q < x₀)) := by
      by_cases hPos : Pos.Nonempty
      · obtain ⟨p₀, hp₀, hp_min⟩ := Finset.exists_min_image Pos ub hPos
        by_cases hNeg : Neg.Nonempty
        · obtain ⟨q₀, hq₀, hq_max⟩ := Finset.exists_max_image Neg lb hNeg
          have hle0 : lb q₀ ≤ ub p₀ := (hlb_le_ub p₀ hp₀ q₀ hq₀).1
          rcases lt_or_eq_of_le hle0 with hlt0 | heq0
          · refine ⟨(lb q₀ + ub p₀) / 2, ?_, ?_⟩
            · intro p hp
              have h1 : ub p₀ ≤ ub p := hp_min p hp
              exact ⟨by linarith, fun _ => by linarith⟩
            · intro q hq
              have h2 : lb q ≤ lb q₀ := hq_max q hq
              exact ⟨by linarith, fun _ => by linarith⟩
          · refine ⟨ub p₀, ?_, ?_⟩
            · intro p hp
              refine ⟨hp_min p hp, fun hsp => ?_⟩
              rw [← heq0]
              exact (hlb_le_ub p hp q₀ hq₀).2 (Or.inl hsp)
            · intro q hq
              refine ⟨(hq_max q hq).trans heq0.le, fun hsq => ?_⟩
              exact (hlb_le_ub p₀ hp₀ q hq).2 (Or.inr hsq)
        · refine ⟨ub p₀ - 1, ?_, ?_⟩
          · intro p hp
            have h1 : ub p₀ ≤ ub p := hp_min p hp
            exact ⟨by linarith, fun _ => by linarith⟩
          · intro q hq
            exact False.elim (hNeg ⟨q, hq⟩)
      · by_cases hNeg : Neg.Nonempty
        · obtain ⟨q₀, hq₀, hq_max⟩ := Finset.exists_max_image Neg lb hNeg
          refine ⟨lb q₀ + 1, ?_, ?_⟩
          · intro p hp
            exact False.elim (hPos ⟨p, hp⟩)
          · intro q hq
            have h2 : lb q ≤ lb q₀ := hq_max q hq
            exact ⟨by linarith, fun _ => by linarith⟩
        · refine ⟨0, ?_, ?_⟩
          · intro p hp
            exact False.elim (hPos ⟨p, hp⟩)
          · intro q hq
            exact False.elim (hNeg ⟨q, hq⟩)
    obtain ⟨x₀, hx0_pos, hx0_neg⟩ := hex_x0
    refine ⟨Fin.cons x₀ x', fun i => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]
    change (a i 0 : ℝ) * x₀ + L i ≤ 0 ∧ (strict i → (a i 0 : ℝ) * x₀ + L i < 0)
    rcases lt_trichotomy (a i 0) 0 with hneg | hzero | hpos
    · have hiNeg : i ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      have hqR : (0 : ℝ) < -(a i 0 : ℝ) := by
        have : (a i 0 : ℝ) < 0 := by exact_mod_cast hneg
        linarith
      obtain ⟨h1, h2⟩ := hx0_neg i hiNeg
      dsimp [lb] at h1 h2
      rw [div_le_iff₀ hqR] at h1
      refine ⟨by linarith, fun hs => ?_⟩
      have h2' := h2 hs
      rw [div_lt_iff₀ hqR] at h2'
      linarith
    · have hzr : (a i 0 : ℝ) = 0 := by exact_mod_cast hzero
      rw [hzr, zero_mul, zero_add]
      exact hzero_row i hzero
    · have hiPos : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have hpR : (0 : ℝ) < (a i 0 : ℝ) := by exact_mod_cast hpos
      obtain ⟨h1, h2⟩ := hx0_pos i hiPos
      dsimp [ub] at h1 h2
      rw [le_div_iff₀ hpR] at h1
      refine ⟨by linarith, fun hs => ?_⟩
      have h2' := h2 hs
      rw [lt_div_iff₀ hpR] at h2'
      linarith
  · right
    let W0 : I ⊕ (I × I) → ℚ := fun idx => if validIdx idx then W idx else 0
    have hW0_nn : ∀ idx, 0 ≤ W0 idx := by
      intro idx
      dsimp [W0]
      by_cases hv : validIdx idx
      · simp [hv, hW_nn idx]
      · simp [hv]
    let w : I → ℚ := fun i =>
      W0 (.inl i) +
      (∑ q : I, W0 (.inr (i, q)) * (-a q 0)) +
      (∑ p : I, W0 (.inr (p, i)) * (a p 0))
    have hw_term2_nn : ∀ p q : I, 0 ≤ W0 (.inr (p, q)) * (-a q 0) := by
      intro p q
      by_cases hv : validIdx (.inr (p, q))
      · exact mul_nonneg (hW0_nn (.inr (p, q))) (by linarith [hv.2])
      · dsimp [W0]; simp [hv]
    have hw_term3_nn : ∀ p q : I, 0 ≤ W0 (.inr (p, q)) * (a p 0) := by
      intro p q
      by_cases hv : validIdx (.inr (p, q))
      · exact mul_nonneg (hW0_nn (.inr (p, q))) hv.1.le
      · dsimp [W0]; simp [hv]
    have hw_nn : ∀ i : I, 0 ≤ w i := by
      intro i
      exact add_nonneg
        (add_nonneg (hW0_nn (.inl i)) (Finset.sum_nonneg (fun q _ => hw_term2_nn i q)))
        (Finset.sum_nonneg (fun p _ => hw_term3_nn p i))
    have hpull : ∀ f : I → ℚ,
        (∑ i : I, w i * f i) =
          (∑ i : I, W0 (.inl i) * f i) +
          (∑ p : I, ∑ q : I, W0 (.inr (p, q)) * ((-a q 0) * f p + (a p 0) * f q)) := by
      intro f
      dsimp only [w]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have hswap :
          (∑ i : I, ∑ p : I, W0 (.inr (p, i)) * a p 0 * f i) =
            ∑ p : I, ∑ q : I, W0 (.inr (p, q)) * a p 0 * f q :=
        Finset.sum_comm
      rw [hswap, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      ring
    have hw_zero : ∀ j : Fin (n + 1), ∑ i : I, w i * a i j = 0 := by
      intro j
      cases j using Fin.cases with
      | zero =>
          rw [hpull (fun i => a i 0)]
          have h1 : (∑ i : I, W0 (.inl i) * a i 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            dsimp [W0, validIdx]
            by_cases hz : a i 0 = 0 <;> simp [hz]
          have h2 : (∑ p : I, ∑ q : I,
              W0 (.inr (p, q)) * ((-a q 0) * a p 0 + (a p 0) * a q 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro p _
            apply Finset.sum_eq_zero
            intro q _
            ring
          rw [h1, h2, add_zero]
      | succ j =>
          rw [hpull (fun i => a i j.succ)]
          have heq_sum :
              (∑ i : I, W0 (.inl i) * a i j.succ) +
                (∑ p : I, ∑ q : I,
                  W0 (.inr (p, q)) * ((-a q 0) * a p j.succ + (a p 0) * a q j.succ)) =
              ∑ idx : I ⊕ (I × I), W idx * a' idx j := by
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
            congr 1
            · apply Finset.sum_congr rfl
              intro i _
              dsimp [W0, validIdx, a']
              by_cases hz : a i 0 = 0 <;> simp [hz]
            · apply Finset.sum_congr rfl
              intro p _
              apply Finset.sum_congr rfl
              intro q _
              dsimp [W0, validIdx, a']
              by_cases hc : 0 < a p 0 ∧ a q 0 < 0
              · simp [hc.1, hc.2]
              · simp [hc]
          rw [heq_sum, hW_zero j]
    have hw_b_ge : (∑ idx : I ⊕ (I × I), W idx * b' idx) ≤ ∑ i : I, w i * b i := by
      rw [hpull b, Fintype.sum_sum_type, Fintype.sum_prod_type]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        dsimp [W0, validIdx, b']
        by_cases hz : a i 0 = 0
        · simp [hz]
        · simp [hz]
          linarith [hW_nn (.inl i)]
      · apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro q _
        dsimp [W0, validIdx, b']
        by_cases hc : 0 < a p 0 ∧ a q 0 < 0
        · simp [hc.1, hc.2]
        · simp [hc]
          linarith [hW_nn (.inr (p, q))]
    refine ⟨w, hw_nn, hw_zero, ?_⟩
    rcases hW_pos with hpos | ⟨hnn, idx, hst_idx, hW_idx⟩
    · exact Or.inl (lt_of_lt_of_le hpos hw_b_ge)
    · right
      refine ⟨le_trans hnn hw_b_ge, ?_⟩
      cases idx with
      | inl i =>
          dsimp [strict'] at hst_idx
          have hW0_i : W0 (.inl i) = W (.inl i) := by
            dsimp [W0, validIdx]; simp [hst_idx.1]
          have hle_wi : W0 (.inl i) ≤ w i := by
            dsimp [w]
            have hs2 := Finset.sum_nonneg (s := (Finset.univ : Finset I))
              (fun q _ => hw_term2_nn i q)
            have hs3 := Finset.sum_nonneg (s := (Finset.univ : Finset I))
              (fun p _ => hw_term3_nn p i)
            linarith
          exact ⟨i, hst_idx.2, lt_of_lt_of_le (by rwa [hW0_i]) hle_wi⟩
      | inr pq =>
          rcases pq with ⟨p, q⟩
          dsimp [strict'] at hst_idx
          have hW0_pq : W0 (.inr (p, q)) = W (.inr (p, q)) := by
            dsimp [W0, validIdx]; simp [hst_idx.1.1, hst_idx.1.2]
          have hW0_pos : 0 < W0 (.inr (p, q)) := by rwa [hW0_pq]
          rcases hst_idx.2 with hsp | hsq
          · have hterm_pos : 0 < W0 (.inr (p, q)) * (-a q 0) :=
              mul_pos hW0_pos (by linarith [hst_idx.1.2])
            have hsingle : W0 (.inr (p, q)) * (-a q 0) ≤
                ∑ q' : I, W0 (.inr (p, q')) * (-a q' 0) :=
              Finset.single_le_sum (fun q' _ => hw_term2_nn p q') (Finset.mem_univ q)
            have hle_wp : (∑ q' : I, W0 (.inr (p, q')) * (-a q' 0)) ≤ w p := by
              dsimp [w]
              have h1 := hW0_nn (.inl p)
              have h3 := Finset.sum_nonneg (s := (Finset.univ : Finset I))
                (fun p' _ => hw_term3_nn p' p)
              linarith
            exact ⟨p, hsp, lt_of_lt_of_le hterm_pos (hsingle.trans hle_wp)⟩
          · have hterm_pos : 0 < W0 (.inr (p, q)) * (a p 0) :=
              mul_pos hW0_pos hst_idx.1.1
            have hsingle : W0 (.inr (p, q)) * (a p 0) ≤
                ∑ p' : I, W0 (.inr (p', q)) * (a p' 0) :=
              Finset.single_le_sum (fun p' _ => hw_term3_nn p' q) (Finset.mem_univ p)
            have hle_wq : (∑ p' : I, W0 (.inr (p', q)) * (a p' 0)) ≤ w q := by
              dsimp [w]
              have h1 := hW0_nn (.inl q)
              have h2 := Finset.sum_nonneg (s := (Finset.univ : Finset I))
                (fun q' _ => hw_term2_nn q q')
              linarith
            exact ⟨q, hsq, lt_of_lt_of_le hterm_pos (hsingle.trans hle_wq)⟩

private lemma fourier_motzkin_fin (n : ℕ) :
    ∀ {I : Type u} [Fintype I] (a : I → Fin n → ℚ) (b : I → ℚ) (strict : I → Prop),
      (∃ x : Fin n → ℝ, ∀ i : I,
        ((∑ j : Fin n, (a i j : ℝ) * x j) + (b i : ℝ) ≤ 0) ∧
        (strict i → (∑ j : Fin n, (a i j : ℝ) * x j) + (b i : ℝ) < 0)) ∨
      (∃ w : I → ℚ,
        (∀ i : I, 0 ≤ w i) ∧
        (∀ j : Fin n, ∑ i : I, w i * a i j = 0) ∧
        (0 < ∑ i : I, w i * b i ∨
          (0 ≤ ∑ i : I, w i * b i ∧ ∃ i : I, strict i ∧ 0 < w i))) := by
  induction n with
  | zero => exact fun a b strict => fourier_motzkin_zero a b strict
  | succ n ih => exact fun a b strict => fourier_motzkin_step n ih a b strict

private lemma dual_sound_local {D : Type*} [Fintype D] (S : Finset (Row D)) :
    DualCertificate S → ¬ Feasible S := by
  rintro ⟨w, hw, ha, hb⟩ ⟨x, hx⟩
  have hid : (∑ r ∈ S, (w r : ℝ) * r.value x) = ((∑ r ∈ S, w r * r.b : ℚ) : ℝ) := by
    have ha' : ∀ j : D, ∑ r ∈ S, (w r : ℝ) * (r.a j : ℝ) = 0 := by
      intro j; exact_mod_cast ha j
    have hzero : (∑ r ∈ S, ∑ j : D, (w r : ℝ) * ((r.a j : ℝ) * x j)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ha' j, zero_mul]
    simp only [Row.value, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hzero, zero_add]
    push_cast
    rfl
  have hterm : ∀ r ∈ S, (w r : ℝ) * r.value x ≤ 0 := by
    intro r hr
    have hw' : 0 ≤ (w r : ℝ) := by exact_mod_cast hw r hr
    exact mul_nonpos_of_nonneg_of_nonpos hw' (hx r hr).1
  rcases hb with hp | ⟨hn, r, hr, hs, hwpos⟩
  · have hsum := Finset.sum_nonpos hterm
    have hp' : 0 < ((∑ r ∈ S, w r * r.b : ℚ) : ℝ) := by exact_mod_cast hp
    linarith
  · have hw' : 0 < (w r : ℝ) := by exact_mod_cast hwpos
    have hneg : (w r : ℝ) * r.value x < 0 := mul_neg_of_pos_of_neg hw' ((hx r hr).2 hs)
    have hsum : (∑ r' ∈ S, (w r' : ℝ) * r'.value x) < ∑ _r' ∈ S, (0 : ℝ) :=
      Finset.sum_lt_sum hterm ⟨r, hr, hneg⟩
    simp only [Finset.sum_const_zero] at hsum
    have hn' : 0 ≤ ((∑ r' ∈ S, w r' * r'.b : ℚ) : ℝ) := by exact_mod_cast hn
    linarith

private lemma motzkin_iff_local {D : Type*} [Fintype D] (S : Finset (Row D)) :
    ¬ Feasible S ↔ DualCertificate S := by
  refine ⟨?_, dual_sound_local S⟩
  intro hnfeas
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let a_fin : {r // r ∈ S} → Fin (Fintype.card D) → ℚ := fun r j => r.1.a (eD.symm j)
  let b_fin : {r // r ∈ S} → ℚ := fun r => r.1.b
  let st_fin : {r // r ∈ S} → Prop := fun r => r.1.strict
  rcases fourier_motzkin_fin (Fintype.card D) a_fin b_fin st_fin with ⟨xf, hxf⟩ | ⟨wf, hwnn, hwz, hwp⟩
  · exfalso
    apply hnfeas
    refine ⟨fun d => xf (eD d), fun r hr => ?_⟩
    have hrow := hxf ⟨r, hr⟩
    have hval : r.value (fun d => xf (eD d)) =
        (∑ j : Fin (Fintype.card D), (a_fin ⟨r, hr⟩ j : ℝ) * xf j) + (r.b : ℝ) := by
      unfold Row.value
      congr 1
      rw [← Equiv.sum_comp eD.symm]
      apply Finset.sum_congr rfl
      intro j _
      simp [a_fin]
    unfold Row.Holds
    rw [hval]
    exact hrow
  · let w : Row D → ℚ := fun r => if hr : r ∈ S then wf ⟨r, hr⟩ else 0
    have hattach : ∀ g : Row D → ℚ,
        (∑ r ∈ S, w r * g r) = ∑ x : {r // r ∈ S}, wf x * g x.1 := by
      intro g
      rw [← Finset.sum_attach S]
      apply Finset.sum_congr rfl
      intro x _
      simp [w, x.2]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro r hr
      simp [w, hr, hwnn ⟨r, hr⟩]
    · intro d
      rw [hattach (fun r => r.a d)]
      have hd : d = eD.symm (eD d) := (eD.symm_apply_apply d).symm
      conv_lhs => arg 2; ext x; rw [hd]
      exact hwz (eD d)
    · rw [hattach (fun r => r.b)]
      rcases hwp with hpos | ⟨hnn, ⟨r, hr⟩, hst, hwpos⟩
      · exact Or.inl hpos
      · refine Or.inr ⟨hnn, r, hr, hst, ?_⟩
        simp [w, hr, hwpos]

private def BoundLocal (p : Prop) (z : ℝ) : Prop := z ≤ 0 ∧ (p → z < 0)

private lemma opposite_holds_iff {D : Type*} [Fintype D] (f : Row D) (p : Prop) (x : D → ℝ) :
    (opposite f p).Holds x ↔ ¬ BoundLocal p (f.value x) := by
  have hop : (opposite f p).value x = -f.value x := by
    simp only [Row.value, opposite, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  unfold Row.Holds BoundLocal
  rw [hop]
  constructor
  · rintro ⟨hn, hs⟩ ⟨hle, hlt⟩
    by_cases hp : p
    · linarith [hlt hp]
    · linarith [hs hp]
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hgt
      exact h ⟨by linarith, fun _ => by linarith⟩
    · intro hnp
      by_contra hge
      exact h ⟨by linarith, fun hp => (hnp hp).elim⟩

private lemma union_bound_iff_dual {D K : Type*} [Fintype D]
    (S : K → Finset (Row D)) (f : K → Row D) (p : Prop) :
    (∀ z ∈ UnionValues S f, BoundLocal p z) ↔
      ∀ k : K, DualCertificate (insert (opposite (f k) p) (S k)) := by
  have hcell : ∀ k : K,
      (∀ x : D → ℝ, (∀ r ∈ S k, r.Holds x) → BoundLocal p ((f k).value x)) ↔
        ¬ Feasible (insert (opposite (f k) p) (S k)) := by
    intro k
    constructor
    · intro h ⟨x, hx⟩
      have ho := hx (opposite (f k) p) (Finset.mem_insert_self _ _)
      have hs : ∀ r ∈ S k, r.Holds x :=
        fun r hr => hx r (Finset.mem_insert.mpr (Or.inr hr))
      exact (opposite_holds_iff (f k) p x).mp ho (h x hs)
    · intro hn x hx
      by_contra hb
      apply hn
      refine ⟨x, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hm
      · exact (opposite_holds_iff (f k) p x).mpr hb
      · exact hx r hm
  constructor
  · intro h k
    rw [← motzkin_iff_local, ← hcell k]
    intro x hx
    exact h ((f k).value x) ⟨k, x, hx, rfl⟩
  · rintro h z ⟨k, x, hx, hval⟩
    rw [← hval]
    exact ((hcell k).mpr ((motzkin_iff_local _).mpr (h k))) x hx

private lemma shifted_bound_local_iff (S : Set ℝ) (t : ℝ) (p : Prop) :
    (∀ z ∈ shifted S t, BoundLocal p z) ↔ (∀ a ∈ S, a ≤ t) ∧ (p → t ∉ S) := by
  unfold BoundLocal shifted
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun hp ht => ?_⟩
    · linarith [(h (a - t) ⟨a, ha, rfl⟩).1]
    · linarith [(h (t - t) ⟨t, ht, rfl⟩).2 hp]
  · rintro ⟨hu, hn⟩ _ ⟨a, ha, rfl⟩
    have hle := hu a ha
    refine ⟨by linarith, fun hp => ?_⟩
    have hne : a ≠ t := fun he => hn hp (he ▸ ha)
    have hlt := lt_of_le_of_ne hle hne
    linarith

private lemma certified_eq_core {E : Type*} (Ω : Set E) (L H h : E → ℝ) (τ η ε : ℝ) :
    Certified Ω L H h τ η ε = Core.Certified Ω L H h τ η ε := rfl

private lemma avals_eq_core {E : Type*} (Ω : Set E) (H h : E → ℝ) (τ η ε : ℝ) :
    Avals Ω H h τ η ε = Core.Avals Ω H h τ η ε := rfl

private lemma bvals_eq_core {E : Type*} (Ω : Set E) (L h : E → ℝ) (τ ε : ℝ) :
    Bvals Ω L h τ ε = Core.Bvals Ω L h τ ε := rfl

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
  refine ⟨fun S => motzkin_iff_local S, ?_⟩
  intro E D K _ _ Ω L H h τ η ε hη R
  rw [← union_bound_iff_dual R.SA R.fA False, ← union_bound_iff_dual R.SB R.fB (0 < η),
    R.exactA, R.exactB, shifted_bound_local_iff, shifted_bound_local_iff,
    certified_eq_core, avals_eq_core, bvals_eq_core]
  have hc := Core.certified_iff_values Ω L H h τ η ε hη
  tauto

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E Ω L H h τ η ε hη
    exact ⟨Core.certified_iff_esup Ω L H h τ η ε hη,
      fun hηpos hat => Core.certified_iff_strict_sup Ω L H h τ η ε hηpos hat⟩
  · exact ⟨Core.T1_extreme_separation, Core.T1_failure, Core.T2_certified,
      Core.T2_no_uniform_strict_gap⟩
  · intro R hR
    have ht3 := Core.T3_zero_observation R hR
    exact ⟨ht3.2.1, ht3.2.2⟩
  · exact ⟨Core.T5_certified, Core.T5_lub, Core.T5_nonattained⟩

private lemma updated_eq_core {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E)
    (q : ℕ) (T₀ : Set E) :
    updated P s Θ q T₀ = Core.updated P s Θ q T₀ := by
  ext x
  simp only [updated, Core.updated, Set.mem_ofPred_eq]
  have hf : failures s Θ x = Core.failures s Θ x := by
    ext i; simp [failures, Core.failures]
  rw [hf]

private lemma qRelax_eq_core {E I : Type*} (P : Set E) (s : Finset I) (Θ : I → Set E) (q : ℕ) :
    qRelax P s Θ q = Core.qRelax P s Θ q := by
  ext x
  simp only [qRelax, Core.qRelax, Set.mem_ofPred_eq]
  have hf : failures s Θ x = Core.failures s Θ x := by
    ext i; simp [failures, Core.failures]
  rw [hf]

private lemma rejected_eq_core {I Y : Type*} [Fintype I] (U : I → Set Y) (y : I → Y) :
    rejected U y = Core.rejected U y := by
  ext i; simp [rejected, Core.rejected]

private lemma conflicts_eq_core {I Y : Type*} [Fintype I] (U V : I → Set Y) :
    conflicts U V = Core.conflicts U V := by
  ext i; simp [conflicts, Core.conflicts]

private lemma compatible_iff_core {I Y : Type*} [Fintype I] (U V : I → Set Y) (r t : ℕ) :
    Compatible U V r t ↔ Core.Compatible U V r t := by
  unfold Compatible Core.Compatible
  simp_rw [rejected_eq_core]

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
  refine ⟨?_, ?_, ?_⟩
  · intro E I Y P s Θ q L H τ η T
    refine ⟨fun T₀ => ?_, fun hLH hr hs hv hreal => ?_⟩
    · rw [updated_eq_core, qRelax_eq_core, qRelax_eq_core]
      exact Core.reserve_update P s Θ q T₀
    · rw [qRelax_eq_core] at hr hs hv hreal ⊢
      simp_rw [updated_eq_core]
      exact Core.reserve_blocks_bilateral P s Θ q L H τ η hLH hr hs hv T hreal
  · intro I Y _ U V q du dv hdu hdv hu hv
    rw [compatible_iff_core, conflicts_eq_core]
    simp_rw [rejected_eq_core]
    exact ⟨Core.residual_conflict_iff U V (q - du) (q - dv) hu hv,
      Core.residual_from_total_budget U V q du dv hdu hdv hu hv⟩
  · intro M q
    rw [compatible_iff_core]
    exact Core.exact_majority_threshold M q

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
  refine ⟨?_, ?_, ?_⟩
  · intro E I _ P s G Θ q δ c hG hsize hc hd x hx y hy
    rw [qRelax_eq_core] at hx hy
    exact Core.majority_diameter_twice hG hsize hc hd x hx y hy
  · intro δ hδ
    have htr : tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ) (Set.Icc (-δ) δ) =
        Core.tripleRelax (Set.Icc (-δ) 0) (Set.Icc 0 δ) (Set.Icc (-δ) δ) := by
      unfold tripleRelax Core.tripleRelax
      rw [qRelax_eq_core]
      rfl
    rw [htr]
    exact Core.T6_radius_sharp δ hδ
  · intro E I _ P s G Θ q δ hG hsize hd x hx y hy
    rw [qRelax_eq_core] at hx hy
    exact ⟨Core.majority_pair hG hsize hx hy,
      Core.majority_common_channel_diam hG hsize hd x hx y hy⟩

end PolyhedralThresholdCert

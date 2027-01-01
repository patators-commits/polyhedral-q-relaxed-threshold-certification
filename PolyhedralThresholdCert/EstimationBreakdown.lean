module

public import PolyhedralThresholdCert
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PolyhedralThresholdCert

open Finset
open scoped BigOperators Classical

noncomputable section

private lemma minimaxBounded_iff_pairedDiamBound
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) (Δ : ℝ) :
    MinimaxBounded P L H h ε q Δ ↔ PairedDiamBound P L H h ε q Δ := by
  constructor
  · rintro ⟨hat_z, hhat⟩ k j u v hFu hFv hconf
    obtain ⟨y, hcu, hcv⟩ := (sensor_bridge h ε q hε u v).mpr hconf
    have hu := (hhat k u y hFu hcu).2
    have hv := (hhat j v y hFv hcv).1
    linarith
  · intro hPD
    refine ⟨fun y => sSup {r : ℝ | ∃ (k : K) (x : D → ℝ),
      Fits (P k) x ∧ Consistent_q h ε q x y ∧ r = (H k).value x} - Δ, ?_⟩
    intro k x y hFx hcx
    set S : Set ℝ := {r : ℝ | ∃ (k' : K) (u : D → ℝ),
      Fits (P k') u ∧ Consistent_q h ε q u y ∧ r = (H k').value u}
    have hmem : (H k).value x ∈ S := ⟨k, x, hFx, hcx, rfl⟩
    have hne : S.Nonempty := ⟨(H k).value x, hmem⟩
    have hub : ∀ r ∈ S, r ≤ (L k).value x + 2 * Δ := by
      rintro r ⟨k', u, hFu, hcu, rfl⟩
      have hconf : (conflicts2eps h ε u x).card ≤ 2 * q :=
        (sensor_bridge h ε q hε u x).mp ⟨y, hcu, hcx⟩
      have hle := hPD k' k u x hFu hFx hconf
      linarith
    have hbdd : BddAbove S := ⟨(L k).value x + 2 * Δ, hub⟩
    have hle1 : (H k).value x ≤ sSup S := le_csSup hbdd hmem
    have hle2 : sSup S ≤ (L k).value x + 2 * Δ := csSup_le hne hub
    change sSup S - Δ - Δ ≤ (L k).value x ∧
      (H k).value x ≤ sSup S - Δ + Δ
    constructor <;> linarith

private lemma pairDiffGt_value
    {D : Type} [Fintype D] (H L : Row D) (c : ℚ) (z : D ⊕ D → ℝ) :
    (pairDiffGt H L c).value z =
      H.value (fun i => z (.inl i)) - L.value (fun i => z (.inr i)) - (c : ℝ) := by
  simp only [pairDiffGt, Row.value, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [Rat.cast_neg, Rat.cast_sub, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma pairDiffGt_holds
    {D : Type} [Fintype D] (H L : Row D) (c : ℚ) (z : D ⊕ D → ℝ) :
    (pairDiffGt H L c).holds z ↔
      (c : ℝ) < H.value (fun i => z (.inl i)) - L.value (fun i => z (.inr i)) := by
  change OK (true = true) ((pairDiffGt H L c).value z) ↔ _
  rw [ok_true, pairDiffGt_value]
  constructor <;> intro hh <;> linarith

private lemma conflicts_card_add_agree_card
    {D : Type} [Fintype D] {M : ℕ}
    (h : Fin M → Row D) (ε : Fin M → ℚ) (u v : D → ℝ) :
    (univ.filter (agrees h ε u v)).card + (conflicts2eps h ε u v).card = M := by
  have hdisj :
      Disjoint (univ.filter (agrees h ε u v)) (conflicts2eps h ε u v) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion :
      univ.filter (agrees h ε u v) ∪ conflicts2eps h ε u v =
        (univ : Finset (Fin M)) := by
    ext i
    by_cases hi : agrees h ε u v i <;> simp [conflicts2eps, miss, hi]
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    Finset.card_univ, Fintype.card_fin]

private lemma pairedDiamBound_iff_dualCertificate
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (Δ : ℚ) :
    PairedDiamBound P L H h ε q (Δ : ℝ) ↔
      ∀ (k j : K) (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        DualCertificate (pairedDiamSys P L H h ε Δ k j G) := by
  constructor
  · intro hPD k j G hG
    rw [dual_iff]
    rintro ⟨z, hz⟩
    rw [pairedDiamSys, fits_insert, pairDiffGt_holds, fits_pair] at hz
    rcases hz with ⟨hgt, hFu, hFv, hag⟩
    set u : D → ℝ := fun i => z (.inl i)
    set v : D → ℝ := fun i => z (.inr i)
    have hsub : G ⊆ univ.filter (agrees h ε u v) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hag i hi⟩
    have hcard_le : G.card ≤ (univ.filter (agrees h ε u v)).card :=
      Finset.card_le_card hsub
    have hsum := conflicts_card_add_agree_card h ε u v
    have hconf : (conflicts2eps h ε u v).card ≤ 2 * q := by omega
    have hle := hPD k j u v hFu hFv hconf
    rw [Rat.cast_mul, Rat.cast_ofNat] at hgt
    linarith
  · intro hDual k j u v hFu hFv hconf
    set G : Finset (Fin M) := univ.filter (agrees h ε u v)
    have hsum : G.card + (conflicts2eps h ε u v).card = M :=
      conflicts_card_add_agree_card h ε u v
    have hG : M ≤ G.card + 2 * q := by omega
    have hnf : ¬ Feasible (pairedDiamSys P L H h ε Δ k j G) :=
      (dual_iff _).mp (hDual k j G hG)
    by_contra hle
    have hlt : 2 * (Δ : ℝ) < (H k).value u - (L j).value v :=
      lt_of_not_ge hle
    apply hnf
    refine ⟨Sum.elim u v, ?_⟩
    rw [pairedDiamSys, fits_insert, pairDiffGt_holds, fits_pair]
    refine ⟨?_, hFu, hFv, ?_⟩
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Rat.cast_mul, Rat.cast_ofNat]
      linarith
    · intro i hi
      simpa [G, Sum.elim_inl, Sum.elim_inr] using (Finset.mem_filter.mp hi).2

private lemma qRobustCertified_of_minimaxBounded
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i)
    (hWF : WF P L H) (Δ η : ℚ) (hΔη : 2 * Δ ≤ η)
    (hMB : MinimaxBounded P L H h ε q (Δ : ℝ)) (τ : ℚ) :
    QRobustCertified P L H h ε q τ η := by
  have hPD : PairedDiamBound P L H h ε q (Δ : ℝ) :=
    (minimaxBounded_iff_pairedDiamBound P L H h ε q hε (Δ : ℝ)).mp hMB
  have hΔηR : 2 * (Δ : ℝ) ≤ (η : ℝ) := by
    have h1 : ((2 * Δ : ℚ) : ℝ) ≤ (η : ℝ) := Rat.cast_le.mpr hΔη
    simpa [Rat.cast_mul, Rat.cast_ofNat] using h1
  refine ⟨hWF, fun k x y hcx => ⟨?_, ?_⟩⟩
  · rintro ⟨hFx, hHx⟩
    refine ⟨hWF, ⟨k, x, hFx, hcx⟩, fun j v hFv hcv => ?_⟩
    have hconf : (conflicts2eps h ε v x).card ≤ 2 * q :=
      (sensor_bridge h ε q hε v x).mp ⟨y, hcv, hcx⟩
    have hdiam := hPD j k v x hFv hFx hconf
    have hLH := hWF k x hFx
    rw [Rat.cast_sub] at hHx
    linarith
  · rintro ⟨hFx, hLx⟩
    refine ⟨hWF, ⟨k, x, hFx, hcx⟩, fun j v hFv hcv => ?_⟩
    have hconf : (conflicts2eps h ε x v).card ≤ 2 * q :=
      (sensor_bridge h ε q hε x v).mp ⟨y, hcx, hcv⟩
    have hdiam := hPD k j x v hFx hFv hconf
    have hLH := hWF k x hFx
    rw [Rat.cast_add] at hLx
    linarith

private lemma minimaxBounded_self_iff_qRobustCertified
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) (Δ : ℚ) :
    MinimaxBounded P H H h ε q (Δ : ℝ) ↔
      ∀ τ : ℚ, QRobustCertified P H H h ε q τ (2 * Δ) := by
  constructor
  · intro hMB τ
    exact qRobustCertified_of_minimaxBounded P H H h ε q hε
      (fun _ _ _ => le_rfl) Δ (2 * Δ) le_rfl hMB τ
  · intro hQ
    rw [minimaxBounded_iff_pairedDiamBound P H H h ε q hε (Δ : ℝ)]
    intro k j u v hFu hFv hconf
    obtain ⟨y, hcu, hcv⟩ := (sensor_bridge h ε q hε u v).mpr hconf
    by_contra hle
    have hlt : (H j).value v + 2 * (Δ : ℝ) < (H k).value u := by
      have := lt_of_not_ge hle
      linarith
    obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn hlt
    have hSafe : Safe P H τ (2 * Δ) j v := by
      refine ⟨hFv, ?_⟩
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
      linarith
    have hCert : CertSafe P H H h ε q τ y :=
      ((hQ τ).2 j v y hcv).1 hSafe
    have hHu : (H k).value u ≤ (τ : ℝ) := hCert.2.2 k u hFu hcu
    linarith

private lemma row_value_eq_linVal_add
    {D : Type} [Fintype D] (r : Row D) (x : D → ℝ) :
    r.value x = linVal r x + (r.b : ℝ) := rfl

private lemma linVal_add_smul
    {D : Type} [Fintype D] (r : Row D) (x d : D → ℝ) (t : ℝ) :
    linVal r (fun i => x i + t * d i) = linVal r x + t * linVal r d := by
  simp only [linVal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma row_value_add_smul
    {D : Type} [Fintype D] (r : Row D) (x d : D → ℝ) (t : ℝ) :
    r.value (fun i => x i + t * d i) = r.value x + t * linVal r d := by
  simp only [row_value_eq_linVal_add, linVal_add_smul]
  ring

private lemma linVal_zero {D : Type} [Fintype D] (r : Row D) :
    linVal r (fun _ => 0) = 0 := by
  simp [linVal]

private lemma fits_add_smul_of_recession
    {D : Type} [Fintype D]
    {S : Finset (Row D)} {x d : D → ℝ} {t : ℝ}
    (hx : Fits S x) (hd : InRecession S d) (ht : 0 ≤ t) :
    Fits S (fun i => x i + t * d i) := by
  intro r hr
  have h1 := hx r hr
  have h2 := hd r hr
  have hval : r.value x ≤ r.value (fun i => x i + t * d i) := by
    rw [row_value_add_smul]
    have hmul : 0 ≤ t * linVal r d := mul_nonneg ht h2
    linarith
  exact ⟨le_trans h1.1 hval, fun hs => lt_of_lt_of_le (h1.2 hs) hval⟩

private lemma sum_A_mul_eq_sum_w_linVal
    {D : Type} [Fintype D]
    (S : Finset (Row D)) (w : Weight D) (x : D → ℝ) :
    ∑ i : D, ((A S w i : ℚ) : ℝ) * x i =
      ∑ r ∈ S, (w r : ℝ) * linVal r x := by
  calc
    ∑ i : D, ((A S w i : ℚ) : ℝ) * x i
        = ∑ i : D, (∑ r ∈ S, (w r : ℝ) * (r.a i : ℝ)) * x i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [A]
    _ = ∑ i : D, ∑ r ∈ S, (w r : ℝ) * ((r.a i : ℝ) * x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r ∈ S, ∑ i : D, (w r : ℝ) * ((r.a i : ℝ) * x i) :=
          Finset.sum_comm
    _ = ∑ r ∈ S, (w r : ℝ) * linVal r x := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [linVal, Finset.mul_sum]

private def zeroB {D : Type} (r : Row D) : Row D :=
  ⟨r.a, 0, false⟩

private def homObjRow {D : Type} (H L : Row D) : Row (D ⊕ D) :=
  ⟨Sum.elim H.a (fun i => -L.a i), 0, true⟩

private lemma zeroB_holds
    {D : Type} [Fintype D] (r : Row D) (x : D → ℝ) :
    (zeroB r).holds x ↔ 0 ≤ linVal r x := by
  simp only [Row.holds, zeroB, Row.value, linVal,
    ok_false, Rat.cast_zero, add_zero]

private lemma linVal_liftL
    {D : Type} [Fintype D] (r : Row D) (z : D ⊕ D → ℝ) :
    linVal (liftL r) z = linVal r (fun i => z (.inl i)) := by
  simp [linVal, liftL, Fintype.sum_sum_type]

private lemma linVal_liftR
    {D : Type} [Fintype D] (r : Row D) (z : D ⊕ D → ℝ) :
    linVal (liftR r) z = linVal r (fun i => z (.inr i)) := by
  simp [linVal, liftR, Fintype.sum_sum_type]

private lemma linVal_agreeHi
    {D : Type} [Fintype D] (r : Row D) (c : ℚ) (z : D ⊕ D → ℝ) :
    linVal (agreeHi r c) z =
      linVal r (fun i => z (.inr i)) - linVal r (fun i => z (.inl i)) := by
  simp only [linVal, agreeHi, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma linVal_agreeLo
    {D : Type} [Fintype D] (r : Row D) (c : ℚ) (z : D ⊕ D → ℝ) :
    linVal (agreeLo r c) z =
      linVal r (fun i => z (.inl i)) - linVal r (fun i => z (.inr i)) := by
  simp only [linVal, agreeLo, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma linVal_homObjRow
    {D : Type} [Fintype D] (H L : Row D) (z : D ⊕ D → ℝ) :
    linVal (homObjRow H L) z =
      linVal H (fun i => z (.inl i)) - linVal L (fun i => z (.inr i)) := by
  simp only [linVal, homObjRow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma homObjRow_holds
    {D : Type} [Fintype D] (H L : Row D) (z : D ⊕ D → ℝ) :
    (homObjRow H L).holds z ↔
      linVal L (fun i => z (.inr i)) < linVal H (fun i => z (.inl i)) := by
  change OK (true = true)
    (linVal (homObjRow H L) z + ((0 : ℚ) : ℝ)) ↔ _
  rw [ok_true, Rat.cast_zero, add_zero, linVal_homObjRow]
  constructor <;> intro hh <;> linarith

private lemma pairSys_obj_bounded_of_recession
    {D : Type} [Fintype D] {M : ℕ}
    (U V : Finset (Row D)) (H L : Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (G : Finset (Fin M))
    (hrec : Feasible (pairSys U V h ε G) →
      ∀ (d_u d_v : D → ℝ), InRecession U d_u → InRecession V d_v →
        (∀ i ∈ G, linVal (h i) d_u = linVal (h i) d_v) →
        linVal H d_u ≤ linVal L d_v) :
    ∃ C : ℝ, ∀ z : D ⊕ D → ℝ, Fits (pairSys U V h ε G) z →
      H.value (fun i => z (.inl i)) - L.value (fun i => z (.inr i)) ≤ C := by
  by_cases hfeas : Feasible (pairSys U V h ε G)
  · set S0 : Finset (Row (D ⊕ D)) := (pairSys U V h ε G).image zeroB
    set obj : Row (D ⊕ D) := homObjRow H L
    set Shom : Finset (Row (D ⊕ D)) := insert obj S0
    have hnotmem : obj ∉ S0 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      have hst : (zeroB r).strict = obj.strict := congrArg Row.strict hr
      simp [zeroB, obj, homObjRow] at hst
    have hinf : ¬ Feasible Shom := by
      rintro ⟨z, hz⟩
      change Fits (insert (homObjRow H L) S0) z at hz
      rw [fits_insert, homObjRow_holds] at hz
      rcases hz with ⟨hlt, hz0⟩
      set d_u : D → ℝ := fun i => z (.inl i)
      set d_v : D → ℝ := fun i => z (.inr i)
      have hrecU : InRecession U d_u := by
        intro r hr
        have hmem : zeroB (liftL r) ∈ S0 := by
          refine Finset.mem_image_of_mem zeroB ?_
          unfold pairSys
          exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem liftL hr))
        have hh := (zeroB_holds (liftL r) z).mp (hz0 _ hmem)
        simpa [linVal_liftL, d_u] using hh
      have hrecV : InRecession V d_v := by
        intro r hr
        have hmem : zeroB (liftR r) ∈ S0 := by
          refine Finset.mem_image_of_mem zeroB ?_
          unfold pairSys
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem liftR hr))
        have hh := (zeroB_holds (liftR r) z).mp (hz0 _ hmem)
        simpa [linVal_liftR, d_v] using hh
      have heqG : ∀ i ∈ G, linVal (h i) d_u = linVal (h i) d_v := by
        intro i hi
        have hmemHi : zeroB (agreeHi (h i) (2 * ε i)) ∈ S0 := by
          refine Finset.mem_image_of_mem zeroB ?_
          unfold pairSys
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
          simp
        have hmemLo : zeroB (agreeLo (h i) (2 * ε i)) ∈ S0 := by
          refine Finset.mem_image_of_mem zeroB ?_
          unfold pairSys
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
          simp
        have hHi := (zeroB_holds _ z).mp (hz0 _ hmemHi)
        have hLo := (zeroB_holds _ z).mp (hz0 _ hmemLo)
        rw [linVal_agreeHi] at hHi
        rw [linVal_agreeLo] at hLo
        change 0 ≤ linVal (h i) d_v - linVal (h i) d_u at hHi
        change 0 ≤ linVal (h i) d_u - linVal (h i) d_v at hLo
        linarith
      have hle := hrec hfeas d_u d_v hrecU hrecV heqG
      change linVal L d_v < linVal H d_u at hlt
      linarith
    obtain ⟨w, hw_nn, hw_A, hw_B⟩ := (dual_iff Shom).mpr hinf
    have hB0 : B Shom w = 0 := by
      unfold B
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrb : r.b = 0 := by
        dsimp only [Shom] at hr
        rcases Finset.mem_insert.mp hr with rfl | hr0
        · rfl
        · rcases Finset.mem_image.mp hr0 with ⟨r', _, rfl⟩
          rfl
      rw [hrb, mul_zero]
    have hUsed : Used Shom w := by
      rcases hw_B with hlt | ⟨_, hu⟩
      · rw [hB0] at hlt
        exact absurd hlt (lt_irrefl 0)
      · exact hu
    have hw_obj_pos : 0 < w obj := by
      rcases hUsed with ⟨r, hr, hst, hpos⟩
      dsimp only [Shom] at hr
      rcases Finset.mem_insert.mp hr with rfl | hr0
      · exact hpos
      · rcases Finset.mem_image.mp hr0 with ⟨r', _, rfl⟩
        simp [zeroB] at hst
    have hw_obj_posR : 0 < (w obj : ℝ) := Rat.cast_pos.mpr hw_obj_pos
    let repB : Row (D ⊕ D) → ℚ := fun r =>
      if hr : r ∈ S0 then (Classical.choose (Finset.mem_image.mp hr)).b else 0
    refine ⟨(∑ r ∈ S0, (w r : ℝ) * (repB r : ℝ)) / (w obj : ℝ) +
      (H.b : ℝ) - (L.b : ℝ), ?_⟩
    intro z hz
    have hsum0 : ∑ r ∈ Shom, (w r : ℝ) * linVal r z = 0 := by
      rw [← sum_A_mul_eq_sum_w_linVal]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [hw_A idx, Rat.cast_zero, zero_mul]
    dsimp only [Shom] at hsum0
    rw [Finset.sum_insert hnotmem] at hsum0
    have hsum_ge :
        ∑ r ∈ S0, (w r : ℝ) * (-(repB r : ℝ)) ≤
          ∑ r ∈ S0, (w r : ℝ) * linVal r z := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hwr : 0 ≤ (w r : ℝ) :=
        Rat.cast_nonneg.mpr (hw_nn r (Finset.mem_insert_of_mem hr))
      have hspec := Classical.choose_spec (Finset.mem_image.mp hr)
      set r' := Classical.choose (Finset.mem_image.mp hr)
      have hr'_fits : 0 ≤ r'.value z := (hz r' hspec.1).1
      have ha_eq : r'.a = r.a := by
        change (zeroB r').a = r.a
        exact congrArg (fun t : Row (D ⊕ D) => t.a) hspec.2
      have hlin_eq : linVal r' z = linVal r z := by
        simp [linVal, ha_eq]
      have hrep : repB r = r'.b := dite_eq_left hr
      rw [row_value_eq_linVal_add, hlin_eq] at hr'_fits
      rw [hrep]
      exact mul_le_mul_of_nonneg_left (by linarith) hwr
    have hprod :
        (w obj : ℝ) * linVal obj z ≤
          ∑ r ∈ S0, (w r : ℝ) * (repB r : ℝ) := by
      have hneg :
          ∑ r ∈ S0, (w r : ℝ) * (-(repB r : ℝ)) =
            -(∑ r ∈ S0, (w r : ℝ) * (repB r : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith
    have hdiv :
        linVal obj z ≤
          (∑ r ∈ S0, (w r : ℝ) * (repB r : ℝ)) / (w obj : ℝ) :=
      (le_div_iff₀ hw_obj_posR).mpr (by simpa only [mul_comm] using hprod)
    dsimp only [obj] at hdiv
    rw [linVal_homObjRow] at hdiv
    rw [row_value_eq_linVal_add, row_value_eq_linVal_add]
    linarith
  · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hfeas⟩

private lemma exists_minimaxBounded_iff_recession
    {D K : Type} [Fintype D] [Fintype K] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) :
    (∃ Δ : ℝ, MinimaxBounded P L H h ε q Δ) ↔
      ∀ (k j : K) (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        Feasible (pairSys (P k) (P j) h ε G) →
        ∀ (d_u d_v : D → ℝ), InRecession (P k) d_u → InRecession (P j) d_v →
          (∀ i ∈ G, linVal (h i) d_u = linVal (h i) d_v) →
          linVal (H k) d_u ≤ linVal (L j) d_v := by
  constructor
  · rintro ⟨Δ, hMB⟩ k j G hG ⟨z, hz⟩ d_u d_v hru hrv heqG
    have hPD := (minimaxBounded_iff_pairedDiamBound P L H h ε q hε Δ).mp hMB
    rw [fits_pair] at hz
    rcases hz with ⟨hFu, hFv, hag⟩
    set u₀ : D → ℝ := fun i => z (.inl i)
    set v₀ : D → ℝ := fun i => z (.inr i)
    have hbound : ∀ t : ℝ, 0 ≤ t →
        ((H k).value u₀ - (L j).value v₀) +
          t * (linVal (H k) d_u - linVal (L j) d_v) ≤ 2 * Δ := by
      intro t ht
      set u : D → ℝ := fun i => u₀ i + t * d_u i
      set v : D → ℝ := fun i => v₀ i + t * d_v i
      have hFu' : Fits (P k) u := fits_add_smul_of_recession hFu hru ht
      have hFv' : Fits (P j) v := fits_add_smul_of_recession hFv hrv ht
      have hsub : G ⊆ univ.filter (agrees h ε u v) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have h1 :
            (h i).value u - (h i).value v =
              (h i).value u₀ - (h i).value v₀ := by
          dsimp only [u, v]
          rw [row_value_add_smul, row_value_add_smul, heqG i hi]
          ring
        have h2 := hag i hi
        unfold agrees at h2 ⊢
        rw [h1]
        exact h2
      have hcard_le : G.card ≤ (univ.filter (agrees h ε u v)).card :=
        Finset.card_le_card hsub
      have hsum := conflicts_card_add_agree_card h ε u v
      have hconf : (conflicts2eps h ε u v).card ≤ 2 * q := by omega
      have hle := hPD k j u v hFu' hFv' hconf
      dsimp only [u, v] at hle
      rw [row_value_add_smul, row_value_add_smul] at hle
      linarith
    by_contra hlt
    have hpos : 0 < linVal (H k) d_u - linVal (L j) d_v := by
      have := lt_of_not_ge hlt
      linarith
    set t : ℝ :=
      max 0 ((2 * Δ + 1 - ((H k).value u₀ - (L j).value v₀)) /
        (linVal (H k) d_u - linVal (L j) d_v))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 :
        (2 * Δ + 1 - ((H k).value u₀ - (L j).value v₀)) /
          (linVal (H k) d_u - linVal (L j) d_v) ≤ t := le_max_right _ _
    have hmul :
        2 * Δ + 1 - ((H k).value u₀ - (L j).value v₀) ≤
          t * (linVal (H k) d_u - linVal (L j) d_v) := by
      have := mul_le_mul_of_nonneg_right ht1 (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    have hb := hbound t ht0
    linarith
  · intro hrec
    have hex : ∀ (k j : K) (G : Finset (Fin M)),
        ∃ C : ℝ, M ≤ G.card + 2 * q → ∀ z : D ⊕ D → ℝ,
          Fits (pairSys (P k) (P j) h ε G) z →
            (H k).value (fun i => z (.inl i)) -
              (L j).value (fun i => z (.inr i)) ≤ C := by
      intro k j G
      by_cases hG : M ≤ G.card + 2 * q
      · obtain ⟨C, hC⟩ :=
          pairSys_obj_bounded_of_recession
            (P k) (P j) (H k) (L j) h ε G (hrec k j G hG)
        exact ⟨C, fun _ => hC⟩
      · exact ⟨0, fun hG' => absurd hG' hG⟩
    let C : K → K → Finset (Fin M) → ℝ :=
      fun k j G => Classical.choose (hex k j G)
    let Btot : ℝ :=
      ∑ k : K, ∑ j : K,
        ∑ G ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j G)
    refine ⟨Btot / 2,
      (minimaxBounded_iff_pairedDiamBound P L H h ε q hε (Btot / 2)).mpr ?_⟩
    intro k j u v hFu hFv hconf
    set G : Finset (Fin M) := univ.filter (agrees h ε u v)
    have hsum : G.card + (conflicts2eps h ε u v).card = M :=
      conflicts_card_add_agree_card h ε u v
    have hG : M ≤ G.card + 2 * q := by omega
    have hFits : Fits (pairSys (P k) (P j) h ε G) (Sum.elim u v) := by
      rw [fits_pair]
      refine ⟨hFu, hFv, fun i hi => ?_⟩
      simpa [G, Sum.elim_inl, Sum.elim_inr] using (Finset.mem_filter.mp hi).2
    have hC : (H k).value u - (L j).value v ≤ C k j G := by
      simpa [C, Sum.elim_inl, Sum.elim_inr] using
        Classical.choose_spec (hex k j G) hG (Sum.elim u v) hFits
    have hle1 : C k j G ≤ max 0 (C k j G) := le_max_right _ _
    have hle2 :
        max 0 (C k j G) ≤
          ∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j G') :=
      Finset.single_le_sum (f := fun G' => max 0 (C k j G'))
        (fun _ _ => le_max_left _ _)
        (Finset.mem_powerset.mpr (Finset.subset_univ G))
    have hle3 :
        (∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j G')) ≤
          ∑ j' : K,
            ∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j' G') :=
      Finset.single_le_sum
        (f := fun j' =>
          ∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j' G'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _)
        (Finset.mem_univ j)
    have hle4 :
        (∑ j' : K,
          ∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k j' G')) ≤ Btot :=
      Finset.single_le_sum
        (f := fun k' => ∑ j' : K,
          ∑ G' ∈ (univ : Finset (Fin M)).powerset, max 0 (C k' j' G'))
        (fun _ _ =>
          Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => le_max_left _ _)
        (Finset.mem_univ k)
    linarith

private lemma unobservable_ray_obstruction
    {D K : Type} [Fintype D] [Fintype K] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i)
    (k : K) (x₀ d : D → ℝ) (G : Finset (Fin M))
    (hFx₀ : Fits (P k) x₀) (hrec : InRecession (P k) d)
    (hG : M ≤ G.card + 2 * q) (hobs : ∀ i ∈ G, linVal (h i) d = 0) :
    ((0 < linVal (H k) d ∨ linVal (L k) d < 0) →
      ∀ Δ : ℝ, ¬ MinimaxBounded P L H h ε q Δ) ∧
    ((∀ r ∈ P k, linVal r d = 0) →
      (linVal (H k) d ≠ 0 ∨ linVal (L k) d ≠ 0) →
      ∀ τ η : ℚ, ¬ QRobustCertified P L H h ε q τ η) := by
  constructor
  · intro hdir Δ hMB
    have hnec :=
      (exists_minimaxBounded_iff_recession P L H h ε q hε).mp ⟨Δ, hMB⟩
    have hfeas : Feasible (pairSys (P k) (P k) h ε G) := by
      refine ⟨Sum.elim x₀ x₀,
        (fits_pair _ _ _ _ _ _).mpr ⟨hFx₀, hFx₀, fun i _ => ?_⟩⟩
      unfold agrees
      simp only [Sum.elim_inl, Sum.elim_inr, sub_self, abs_zero]
      have h0 : (0 : ℝ) ≤ (ε i : ℝ) := Rat.cast_nonneg.mpr (hε i)
      linarith
    have hrec0 : InRecession (P k) (fun _ => 0) := by
      intro r _
      simp [linVal]
    rcases hdir with hHpos | hLneg
    · have hle := hnec k k G hG hfeas d (fun _ => 0) hrec hrec0
        (fun i hi => by rw [hobs i hi, linVal_zero])
      rw [linVal_zero] at hle
      linarith
    · have hle := hnec k k G hG hfeas (fun _ => 0) d hrec0 hrec
        (fun i hi => by rw [hobs i hi, linVal_zero])
      rw [linVal_zero] at hle
      linarith
  · intro hline hnz τ η hQ
    let x : ℝ → D → ℝ := fun t i => x₀ i + t * d i
    have hx_fits : ∀ t : ℝ, Fits (P k) (x t) := by
      intro t r hr
      have hval : r.value (x t) = r.value x₀ := by
        dsimp only [x]
        rw [row_value_add_smul, hline r hr, mul_zero, add_zero]
      have h0 := hFx₀ r hr
      exact ⟨by rw [hval]; exact h0.1,
        fun hs => by rw [hval]; exact h0.2 hs⟩
    have hx_bridge : ∀ t₁ t₂ : ℝ, ∃ y : Fin M → ℝ,
        Consistent_q h ε q (x t₁) y ∧ Consistent_q h ε q (x t₂) y := by
      intro t₁ t₂
      apply (sensor_bridge h ε q hε (x t₁) (x t₂)).mpr
      have hsub : G ⊆ univ.filter (agrees h ε (x t₁) (x t₂)) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        unfold agrees
        have h1 : (h i).value (x t₁) = (h i).value x₀ := by
          dsimp only [x]
          rw [row_value_add_smul, hobs i hi, mul_zero, add_zero]
        have h2 : (h i).value (x t₂) = (h i).value x₀ := by
          dsimp only [x]
          rw [row_value_add_smul, hobs i hi, mul_zero, add_zero]
        rw [h1, h2, sub_self, abs_zero]
        have h0 : (0 : ℝ) ≤ (ε i : ℝ) := Rat.cast_nonneg.mpr (hε i)
        linarith
      have hcard_le :
          G.card ≤ (univ.filter (agrees h ε (x t₁) (x t₂))).card :=
        Finset.card_le_card hsub
      have hsum := conflicts_card_add_agree_card h ε (x t₁) (x t₂)
      omega
    rcases hnz with hHne | hLne
    · set t₁ : ℝ :=
        (((τ - η : ℚ) : ℝ) - (H k).value x₀) / linVal (H k) d
      set t₂ : ℝ :=
        ((τ : ℝ) + 1 - (H k).value x₀) / linVal (H k) d
      obtain ⟨y, hc1, hc2⟩ := hx_bridge t₁ t₂
      have hSafe : Safe P H τ η k (x t₁) := by
        refine ⟨hx_fits t₁, ?_⟩
        dsimp only [x, t₁]
        rw [row_value_add_smul, div_mul_cancel₀ _ hHne]
        linarith
      have hCert := (hQ.2 k (x t₁) y hc1).1 hSafe
      have hle : (H k).value (x t₂) ≤ (τ : ℝ) :=
        hCert.2.2 k (x t₂) (hx_fits t₂) hc2
      dsimp only [x, t₂] at hle
      rw [row_value_add_smul, div_mul_cancel₀ _ hHne] at hle
      linarith
    · set t₁ : ℝ :=
        (((τ + η : ℚ) : ℝ) + 1 - (L k).value x₀) / linVal (L k) d
      set t₂ : ℝ :=
        ((τ : ℝ) - (L k).value x₀) / linVal (L k) d
      obtain ⟨y, hc1, hc2⟩ := hx_bridge t₁ t₂
      have hViol : Viol P L τ η k (x t₁) := by
        refine ⟨hx_fits t₁, ?_⟩
        dsimp only [x, t₁]
        rw [row_value_add_smul, div_mul_cancel₀ _ hLne]
        linarith
      have hCert := (hQ.2 k (x t₁) y hc1).2 hViol
      have hlt : (τ : ℝ) < (L k).value (x t₂) :=
        hCert.2.2 k (x t₂) (hx_fits t₂) hc2
      dsimp only [x, t₂] at hlt
      rw [row_value_add_smul, div_mul_cancel₀ _ hLne] at hlt
      linarith

private lemma augVec_castAdd {α : Type*} {M r : ℕ}
    (a : Fin M → α) (b : Fin r → α) (i : Fin M) :
    augVec a b (Fin.castAdd r i) = a i := by
  have hlt : (Fin.castAdd r i).val < M := i.isLt
  simp only [augVec, dite_eq_left hlt]
  apply congrArg a
  apply Fin.ext
  rfl

private lemma augVec_natAdd {α : Type*} {M r : ℕ}
    (a : Fin M → α) (b : Fin r → α) (j : Fin r) :
    augVec a b (Fin.natAdd M j) = b j := by
  have hlt : ¬ (Fin.natAdd M j).val < M := by
    change ¬ M + j.val < M
    omega
  unfold augVec
  rw [dite_eq_right hlt]
  apply congrArg b
  apply Fin.ext
  change M + j.val - M = j.val
  omega

private lemma card_miss_aug {M r : ℕ}
    (P : Fin M → Prop) (Q : Fin r → Prop) (R : Fin (M + r) → Prop)
    (h1 : ∀ i : Fin M, R (Fin.castAdd r i) ↔ P i)
    (h2 : ∀ j : Fin r, R (Fin.natAdd M j) ↔ Q j) :
    (miss (univ : Finset (Fin (M + r))) R).card =
      (miss (univ : Finset (Fin M)) P).card +
        (miss (univ : Finset (Fin r)) Q).card := by
  set s1 : Finset (Fin (M + r)) :=
    (miss (univ : Finset (Fin M)) P).image (Fin.castAdd r)
  set s2 : Finset (Fin (M + r)) :=
    (miss (univ : Finset (Fin r)) Q).image (Fin.natAdd M)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
    have hv : M + j.val = i.val := congrArg Fin.val heq
    have hi := i.isLt
    omega
  have hunion : miss (univ : Finset (Fin (M + r))) R = s1 ∪ s2 := by
    ext x
    dsimp only [s1, s2]
    simp only [Finset.mem_union, Finset.mem_image, miss,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hR
      by_cases hx : x.val < M
      · let i : Fin M := ⟨x.val, hx⟩
        have hxi : Fin.castAdd r i = x := Fin.ext rfl
        left
        refine ⟨i, ?_, hxi⟩
        rw [← h1 i, hxi]
        exact hR
      · let j : Fin r := ⟨x.val - M, by have := x.isLt; omega⟩
        have hxj : Fin.natAdd M j = x := by
          apply Fin.ext
          change M + (x.val - M) = x.val
          omega
        right
        refine ⟨j, ?_, hxj⟩
        rw [← h2 j, hxj]
        exact hR
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact (h1 i).not.mpr hi
      · exact (h2 j).not.mpr hj
  have hinj1 : Function.Injective (Fin.castAdd r : Fin M → Fin (M + r)) := by
    intro a b hab
    apply Fin.ext
    exact congrArg (fun t : Fin (M + r) => t.val) hab
  have hinj2 : Function.Injective (Fin.natAdd M : Fin r → Fin (M + r)) := by
    intro a b hab
    apply Fin.ext
    have hv : M + a.val = M + b.val := congrArg Fin.val hab
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  dsimp only [s1, s2]
  rw [Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2]

private lemma consistent_aug_one_iff
    {D : Type} [Fintype D] {M : ℕ}
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (h₁ : Fin 1 → Row D) (ε₁ : Fin 1 → ℚ)
    (x : D → ℝ) (y : Fin M → ℝ) (y₁ : Fin 1 → ℝ) :
    Consistent_q (augVec h h₁) (augVec ε ε₁) (q + 1) x (augVec y y₁) ↔
      Consistent_q h ε q x y ∨
        (Consistent_q h ε (q + 1) x y ∧ clean h₁ ε₁ x y₁ (0 : Fin 1)) := by
  unfold Consistent_q
  have hcard := card_miss_aug (clean h ε x y) (clean h₁ ε₁ x y₁)
    (clean (augVec h h₁) (augVec ε ε₁) x (augVec y y₁))
    (fun i => by simp [clean, augVec_castAdd])
    (fun j => by simp [clean, augVec_natAdd])
  rw [hcard]
  by_cases hc : clean h₁ ε₁ x y₁ (0 : Fin 1)
  · have h0 : (miss (univ : Finset (Fin 1)) (clean h₁ ε₁ x y₁)).card = 0 := by
      have heq : miss (univ : Finset (Fin 1)) (clean h₁ ε₁ x y₁) = ∅ := by
        ext j
        have hj0 : j = 0 := Subsingleton.elim j 0
        simp [miss, hj0, hc]
      rw [heq, Finset.card_empty]
    rw [h0, add_zero]
    constructor
    · intro hle
      exact Or.inr ⟨hle, hc⟩
    · rintro (hle | ⟨hle, _⟩) <;> omega
  · have h1 : (miss (univ : Finset (Fin 1)) (clean h₁ ε₁ x y₁)).card = 1 := by
      have heq :
          miss (univ : Finset (Fin 1)) (clean h₁ ε₁ x y₁) =
            ({0} : Finset (Fin 1)) := by
        ext j
        have hj0 : j = 0 := Subsingleton.elim j 0
        simp [miss, hj0, hc]
      rw [heq, Finset.card_singleton]
    rw [h1]
    constructor
    · intro hle
      exact Or.inl (by omega)
    · rintro (hle | ⟨_, hc'⟩)
      · omega
      · exact absurd hc' hc

private lemma augmentation_obstruction
    {D K : Type} [Fintype D] {M : ℕ}
    (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i)
    (r s : ℕ) (h_new : Fin r → Row D) (ε_new : Fin r → ℚ)
    (hrs : r ≤ 2 * s) (hε_new : ∀ i, 0 ≤ ε_new i) :
    (∀ u v : D → ℝ, (conflicts2eps h ε u v).card ≤ 2 * q →
      (conflicts2eps (augVec h h_new) (augVec ε ε_new) u v).card ≤ 2 * (q + s)) ∧
    (∀ Δ : ℝ,
      MinimaxBounded P L H (augVec h h_new) (augVec ε ε_new) (q + s) Δ →
        MinimaxBounded P L H h ε q Δ) ∧
    (∀ τ η : ℚ,
      QRobustCertified P L H (augVec h h_new) (augVec ε ε_new) (q + s) τ η →
        QRobustCertified P L H h ε q τ η) := by
  have hε_aug : ∀ i : Fin (M + r), 0 ≤ augVec ε ε_new i := by
    intro i
    unfold augVec
    by_cases hi : i.val < M
    · rw [dite_eq_left hi]
      exact hε _
    · rw [dite_eq_right hi]
      exact hε_new _
  have hconf_aug : ∀ u v : D → ℝ, (conflicts2eps h ε u v).card ≤ 2 * q →
      (conflicts2eps (augVec h h_new) (augVec ε ε_new) u v).card ≤
        2 * (q + s) := by
    intro u v hconf
    unfold conflicts2eps
    have hcard := card_miss_aug (agrees h ε u v) (agrees h_new ε_new u v)
      (agrees (augVec h h_new) (augVec ε ε_new) u v)
      (fun i => by simp [agrees, augVec_castAdd])
      (fun j => by simp [agrees, augVec_natAdd])
    rw [hcard]
    have hr_le : (miss (univ : Finset (Fin r)) (agrees h_new ε_new u v)).card ≤ r := by
      calc
        (miss (univ : Finset (Fin r)) (agrees h_new ε_new u v)).card
            ≤ (univ : Finset (Fin r)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
        _ = r := by rw [Finset.card_univ, Fintype.card_fin]
    unfold conflicts2eps at hconf
    omega
  refine ⟨hconf_aug, ?_, ?_⟩
  · intro Δ hMB
    rw [minimaxBounded_iff_pairedDiamBound P L H h ε q hε Δ]
    have hPD := (minimaxBounded_iff_pairedDiamBound P L H
      (augVec h h_new) (augVec ε ε_new) (q + s) hε_aug Δ).mp hMB
    intro k j u v hFu hFv hconf
    exact hPD k j u v hFu hFv (hconf_aug u v hconf)
  · intro τ η hQ
    refine ⟨hQ.1, fun k x y hcx => ⟨?_, ?_⟩⟩
    · intro hSafe
      refine ⟨hQ.1, ⟨k, x, hSafe.1, hcx⟩, fun j v hFv hcv => ?_⟩
      have hconf : (conflicts2eps h ε x v).card ≤ 2 * q :=
        (sensor_bridge h ε q hε x v).mp ⟨y, hcx, hcv⟩
      obtain ⟨y', hcx', hcv'⟩ :=
        (sensor_bridge (augVec h h_new) (augVec ε ε_new) (q + s) hε_aug x v).mpr
          (hconf_aug x v hconf)
      have hCert := (hQ.2 k x y' hcx').1 hSafe
      exact hCert.2.2 j v hFv hcv'
    · intro hViol
      refine ⟨hQ.1, ⟨k, x, hViol.1, hcx⟩, fun j v hFv hcv => ?_⟩
      have hconf : (conflicts2eps h ε x v).card ≤ 2 * q :=
        (sensor_bridge h ε q hε x v).mp ⟨y, hcx, hcv⟩
      obtain ⟨y', hcx', hcv'⟩ :=
        (sensor_bridge (augVec h h_new) (augVec ε ε_new) (q + s) hε_aug x v).mpr
          (hconf_aug x v hconf)
      have hCert := (hQ.2 k x y' hcx').2 hViol
      exact hCert.2.2 j v hFv hcv'

private lemma augmentation_sharp_threshold
    {D K : Type} [Fintype D]
    (P : K → Finset (Row D)) (q : ℕ)
    (f : Row D) (s r : ℕ)
    (hsep : ∃ (k j : K) (u v : D → ℝ),
      Fits (P k) u ∧ Fits (P j) v ∧ f.value u ≠ f.value v) :
    MinimaxBounded P (fun _ => f) (fun _ => f)
      (augVec (fun _ : Fin (2 * q) => f) (fun _ : Fin r => f))
      (augVec (fun _ : Fin (2 * q) => (0 : ℚ)) (fun _ : Fin r => (0 : ℚ)))
      (q + s) 0 ↔ 2 * s + 1 ≤ r := by
  set h_aug : Fin (2 * q + r) → Row D :=
    augVec (fun _ : Fin (2 * q) => f) (fun _ : Fin r => f)
  set ε_aug : Fin (2 * q + r) → ℚ :=
    augVec (fun _ : Fin (2 * q) => (0 : ℚ)) (fun _ : Fin r => (0 : ℚ))
  have hh_eq : ∀ i, h_aug i = f := by
    intro i
    dsimp only [h_aug]
    unfold augVec
    by_cases hi : i.val < 2 * q
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
  have hε_eq : ∀ i, ε_aug i = 0 := by
    intro i
    dsimp only [ε_aug]
    unfold augVec
    by_cases hi : i.val < 2 * q
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
  have hε_nn : ∀ i, 0 ≤ ε_aug i := by
    intro i
    simpa only [hε_eq i] using (le_rfl : (0 : ℚ) ≤ 0)
  have hag_iff :
      ∀ u v i, agrees h_aug ε_aug u v i ↔ f.value u = f.value v := by
    intro u v i
    unfold agrees
    rw [hh_eq i, hε_eq i, Rat.cast_zero, mul_zero,
      abs_nonpos_iff, sub_eq_zero]
  have hcard_ne : ∀ u v, f.value u ≠ f.value v →
      (conflicts2eps h_aug ε_aug u v).card = 2 * q + r := by
    intro u v hne
    have heq :
        conflicts2eps h_aug ε_aug u v =
          (univ : Finset (Fin (2 * q + r))) := by
      ext i
      simp [conflicts2eps, miss, hag_iff, hne]
    rw [heq, Finset.card_univ, Fintype.card_fin]
  rw [minimaxBounded_iff_pairedDiamBound
    P (fun _ => f) (fun _ => f) h_aug ε_aug (q + s) hε_nn 0]
  constructor
  · intro hPD
    rcases hsep with ⟨k, j, u, v, hFu, hFv, hne⟩
    by_contra hlt
    have hle1 : (conflicts2eps h_aug ε_aug u v).card ≤ 2 * (q + s) := by
      rw [hcard_ne u v hne]
      omega
    have hle2 : (conflicts2eps h_aug ε_aug v u).card ≤ 2 * (q + s) := by
      rw [hcard_ne v u (Ne.symm hne)]
      omega
    have h1 := hPD k j u v hFu hFv hle1
    have h2 := hPD j k v u hFv hFu hle2
    exact hne (by linarith)
  · intro hr k j u v _ _ hconf
    by_cases heq : f.value u = f.value v
    · linarith
    · rw [hcard_ne u v heq] at hconf
      omega

/-- Minimax diameter duality and rational certification, the threshold bridge and its
point-functional converse, exact recession criteria and unobservable-direction obstructions,
and sharp sensor-augmentation limits for finite polyhedral estimation models. -/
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
        (q + s) 0 ↔ 2 * s + 1 ≤ r)) :=
  ⟨fun Δ => minimaxBounded_iff_pairedDiamBound P L H h ε q hε Δ,
   fun Δ =>
     (minimaxBounded_iff_pairedDiamBound P L H h ε q hε (Δ : ℝ)).trans
       (pairedDiamBound_iff_dualCertificate P L H h ε q Δ),
   fun hWF Δ η hΔη hMB τ =>
     qRobustCertified_of_minimaxBounded P L H h ε q hε hWF Δ η hΔη hMB τ,
   fun Δ => minimaxBounded_self_iff_qRobustCertified P H h ε q hε Δ,
   exists_minimaxBounded_iff_recession P L H h ε q hε,
   fun k x₀ d G hFx₀ hrec hG hobs =>
     unobservable_ray_obstruction P L H h ε q hε k x₀ d G hFx₀ hrec hG hobs,
   fun h₁ ε₁ x y y₁ => consistent_aug_one_iff h ε q h₁ ε₁ x y y₁,
   fun r s h_new ε_new hrs hε_new =>
     augmentation_obstruction P L H h ε q hε r s h_new ε_new hrs hε_new,
   fun f s r hsep => augmentation_sharp_threshold P q f s r hsep⟩

end

end PolyhedralThresholdCert

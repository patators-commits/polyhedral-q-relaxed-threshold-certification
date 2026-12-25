module

public import PolyhedralThresholdCert.Defs
public import PolyhedralThresholdCert.Core
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

set_option maxHeartbeats 1600000

namespace PolyhedralThresholdCert

open Finset
open scoped BigOperators Classical

noncomputable section



lemma ok_false (z : ℝ) : OK (false = true) z ↔ 0 ≤ z :=
  ⟨And.left, fun h => ⟨h, fun h' => by cases h'⟩⟩
lemma ok_true (z : ℝ) : OK (true = true) z ↔ 0 < z :=
  ⟨fun h => h.2 rfl, fun h => ⟨h.le, fun _ => h⟩⟩


variable {D : Type} [Fintype D]


private lemma line {I : Type} (W : Finset I) (a b : I → ℚ) (s : I → Prop)
    (hz : ∀ i ∈ W, a i = 0 → OK (s i) (b i))
    (hp : ∀ i ∈ W, ∀ j ∈ W, 0 < a i → a j < 0 →
      OK (s i ∨ s j) (-a j * b i + a i * b j)) :
    ∃ t : ℚ, ∀ i ∈ W, OK (s i) (a i * t + b i) := by
  let L := W.filter fun i => 0 < a i
  let U := W.filter fun i => a i < 0
  let l : I → ℚ := fun i => -b i / a i
  let u : I → ℚ := fun i => b i / -a i
  have cross (i : I) (hi : i ∈ L) (j : I) (hj : j ∈ U) :
      l i ≤ u j ∧ (s i ∨ s j → l i < u j) := by
    obtain ⟨wi, ai⟩ := mem_filter.mp hi
    obtain ⟨wj, aj⟩ := mem_filter.mp hj
    have h := hp i wi j wj ai aj
    change -b i / a i ≤ b j / -a j ∧
      (s i ∨ s j → -b i / a i < b j / -a j)
    refine ⟨(div_le_div_iff₀ ai (neg_pos.mpr aj)).mpr ?_,
      fun hs => (div_lt_div_iff₀ ai (neg_pos.mpr aj)).mpr ?_⟩
    · linarith only [h.1]
    · linarith only [h.2 hs]
  suffices ∃ t : ℚ, (∀ i ∈ L, l i ≤ t ∧ (s i → l i < t)) ∧
      (∀ j ∈ U, t ≤ u j ∧ (s j → t < u j)) by
    obtain ⟨t, hl, hu⟩ := this
    refine ⟨t, fun i hi => ?_⟩
    rcases lt_trichotomy (a i) 0 with h | h | h
    · have g := hu i (mem_filter.mpr ⟨hi, h⟩)
      have hn := neg_pos.mpr h
      refine ⟨?_, fun hs => ?_⟩
      · linarith only [(le_div_iff₀ hn).mp g.1]
      · linarith only [(lt_div_iff₀ hn).mp (g.2 hs)]
    · simpa only [h, zero_mul, zero_add] using hz i hi h
    · have g := hl i (mem_filter.mpr ⟨hi, h⟩)
      refine ⟨?_, fun hs => ?_⟩
      · linarith only [(div_le_iff₀ h).mp g.1]
      · linarith only [(div_lt_iff₀ h).mp (g.2 hs)]
  by_cases hL : L.Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_max_image L l hL
    by_cases hU : U.Nonempty
    · obtain ⟨j, hj, hn⟩ := exists_min_image U u hU
      have hij := (cross i hi j hj).1
      refine ⟨(l i + u j) / 2, fun k hk => ⟨?_, fun hs => ?_⟩,
        fun k hk => ⟨?_, fun hs => ?_⟩⟩
      · linarith only [hm k hk, hij]
      · linarith only [hm k hk, (cross k hk j hj).2 (Or.inl hs)]
      · linarith only [hn k hk, hij]
      · linarith only [hn k hk, (cross i hi k hk).2 (Or.inr hs)]
    · exact ⟨l i + 1,
        fun k hk => ⟨by linarith only [hm k hk],
          fun _ => by linarith only [hm k hk]⟩,
        fun k hk => (hU ⟨k, hk⟩).elim⟩
  · by_cases hU : U.Nonempty
    · obtain ⟨j, hj, hn⟩ := exists_min_image U u hU
      exact ⟨u j - 1, fun k hk => (hL ⟨k, hk⟩).elim,
        fun k hk => ⟨by linarith only [hn k hk],
          fun _ => by linarith only [hn k hk]⟩⟩
    · exact ⟨0, fun k hk => (hL ⟨k, hk⟩).elim,
        fun k hk => (hU ⟨k, hk⟩).elim⟩

private lemma castSum {ι : Type} (s : Finset ι) (f : ι → ℚ) :
    ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, (f i : ℝ) :=
  map_sum (Rat.castHom ℝ) _ s

private lemma weighted (S : Finset (Row D)) (w : Weight D) (x : D → ℝ) :
    ∑ r ∈ S, (w r : ℝ) * r.value x
      = (∑ i, (A S w i : ℝ) * x i) + (B S w : ℝ) := by
  simp only [Row.value, A, B, castSum, Rat.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem motzkin_sound (S : Finset (Row D)) (h : DualCertificate S) :
    ¬ Feasible S := by
  rintro ⟨x, hx⟩
  obtain ⟨w, hw, hA, hB⟩ := h
  have key := weighted S w x
  simp only [hA, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at key
  have term : ∀ r ∈ S, 0 ≤ (w r : ℝ) * r.value x := fun r hr =>
    mul_nonneg (Rat.cast_nonneg.mpr (hw r hr)) (hx r hr).1
  have hsum : 0 ≤ ∑ r ∈ S, (w r : ℝ) * r.value x := Finset.sum_nonneg term
  rcases hB with hB | ⟨hB, r, hr, hs, hpos⟩
  · have hB' : (B S w : ℝ) < 0 := by exact_mod_cast hB
    linarith
  · have hlt : 0 < (w r : ℝ) * r.value x :=
      mul_pos (Rat.cast_pos.mpr hpos) ((hx r hr).2 hs)
    have hle : (w r : ℝ) * r.value x ≤ ∑ r ∈ S, (w r : ℝ) * r.value x :=
      Finset.single_le_sum term hr
    have hB' : (B S w : ℝ) ≤ 0 := by exact_mod_cast hB
    linarith

theorem feasible_of_feasibleQ (S : Finset (Row D)) (h : FeasibleQ S) :
    Feasible S := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => (x i : ℝ), fun r hr => ?_⟩
  have hv : r.value (fun i => (x i : ℝ))
      = (((∑ i, r.a i * x i) + r.b : ℚ) : ℝ) := by
    simp only [Row.value, Rat.cast_add, castSum, Rat.cast_mul]
  obtain ⟨h0, h1⟩ := hx r hr
  unfold Row.holds OK
  rw [hv]
  exact ⟨Rat.cast_nonneg.mpr h0, fun hs => Rat.cast_pos.mpr (h1 hs)⟩

private def admissible (S : Finset (Row D)) (J : Finset D) (w : Weight D) : Prop :=
  (∀ r ∈ S, 0 ≤ w r) ∧ ∀ i, i ∉ J → A S w i = 0
private def evQ (S : Finset (Row D)) (w : Weight D) (x : D → ℚ) : ℚ :=
  (∑ i, A S w i * x i) + B S w

private lemma fm (S : Finset (Row D)) (hd : ¬ DualCertificate S)
    (J : Finset D) :
    ∀ W : Finset (Weight D), ∃ x : D → ℚ, ∀ w ∈ W,
      admissible S J w → OK (Used S w) (evQ S w x) := by
  induction J using Finset.induction_on with
  | empty =>
    intro W
    refine ⟨fun _ => 0, fun w _ hw => ?_⟩
    simp only [evQ, mul_zero, sum_const_zero, zero_add]
    have ha : ∀ i, A S w i = 0 := fun i => hw.2 i (notMem_empty i)
    exact ⟨le_of_not_gt fun h => hd ⟨w, hw.1, ha, .inl h⟩,
      fun hu => lt_of_not_ge fun h => hd ⟨w, hw.1, ha, .inr ⟨h, hu⟩⟩⟩
  | @insert i J hi ih =>
    intro W
    let mix (w v : Weight D) : Weight D :=
      fun r => -A S v i * w r + A S w i * v r
    let T := W ∪ W.biUnion (fun w => W.image (mix w))
    obtain ⟨x, hx⟩ := ih T
    let V := W.filter (admissible S (insert i J))
    have hz (w : Weight D) (hw : w ∈ V) (ha : A S w i = 0) :
        OK (Used S w) (evQ S w x) := by
      obtain ⟨hm, hn, hc⟩ := mem_filter.mp hw
      refine hx w (mem_union.mpr (.inl hm)) ⟨hn, fun j hj => ?_⟩
      by_cases hji : j = i
      · exact hji.symm ▸ ha
      · exact hc j (by simp [hji, hj])
    have hp (w : Weight D) (hw : w ∈ V) (v : Weight D) (hv : v ∈ V)
        (pw : 0 < A S w i) (nv : A S v i < 0) :
        OK (Used S w ∨ Used S v)
          (-A S v i * evQ S w x + A S w i * evQ S v x) := by
      obtain ⟨wm, wn, wc⟩ := mem_filter.mp hw
      obtain ⟨vm, vn, vc⟩ := mem_filter.mp hv
      have lin (c : Row D → ℚ) :
          (∑ r ∈ S, mix w v r * c r) =
          -A S v i * (∑ r ∈ S, w r * c r) +
            A S w i * (∑ r ∈ S, v r * c r) := by
        simp only [mix, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
      have ha (j : D) : A S (mix w v) j =
          -A S v i * A S w j + A S w i * A S v j :=
        lin (fun r => r.a j)
      have hb : B S (mix w v) =
          -A S v i * B S w + A S w i * B S v := lin Row.b
      have hm : mix w v ∈ T :=
        mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨w, wm, mem_image.mpr ⟨v, vm, rfl⟩⟩))
      have hn (r) (hr : r ∈ S) : 0 ≤ mix w v r :=
        add_nonneg (mul_nonneg (neg_pos.mpr nv).le (wn r hr))
          (mul_nonneg pw.le (vn r hr))
      have hc (j) (hj : j ∉ J) : A S (mix w v) j = 0 := by
        rw [ha]
        by_cases hji : j = i
        · subst j
          ring
        · have hj' : j ∉ insert i J := by simp [hji, hj]
          rw [wc j hj', vc j hj']
          ring
      have he : evQ S (mix w v) x =
          -A S v i * evQ S w x + A S w i * evQ S v x := by
        unfold evQ
        rw [hb]
        simp only [ha, add_mul, sum_add_distrib, mul_add,
          Finset.mul_sum, mul_assoc]
        <;> ring
      have hh := hx (mix w v) hm ⟨hn, hc⟩
      rw [he] at hh
      refine ⟨hh.1, fun hu => hh.2 ?_⟩
      rcases hu with ⟨r, hr, hs, hp'⟩ | ⟨r, hr, hs, hp'⟩
      · exact ⟨r, hr, hs, add_pos_of_pos_of_nonneg
          (mul_pos (neg_pos.mpr nv) hp') (mul_nonneg pw.le (vn r hr))⟩
      · exact ⟨r, hr, hs, add_pos_of_nonneg_of_pos
          (mul_nonneg (neg_pos.mpr nv).le (wn r hr)) (mul_pos pw hp')⟩
    obtain ⟨t, ht⟩ := line V (fun w => A S w i)
      (fun w => evQ S w x) (Used S) hz hp
    refine ⟨fun j => (if j = i then t else 0) + x j, fun w hw hw' => ?_⟩
    have h := ht w (mem_filter.mpr ⟨hw, hw'⟩)
    simpa [evQ, mul_add, Finset.sum_add_distrib, mul_ite, add_assoc] using h

private lemma primal_of_no_dual (S : Finset (Row D))
    (hd : ¬ DualCertificate S) : FeasibleQ S := by
  let e (r : Row D) : Weight D := fun s => if s = r then 1 else 0
  obtain ⟨x, hx⟩ := fm S hd univ (S.image e)
  refine ⟨x, fun r hr => ?_⟩
  have hn : admissible S univ (e r) := by
    refine ⟨fun s _ => ?_, fun i hi => (hi (mem_univ i)).elim⟩
    unfold e
    split <;> norm_num
  have h := hx (e r) (mem_image.mpr ⟨r, hr, rfl⟩) hn
  have ha (i : D) : A S (e r) i = r.a i := by
    simp [A, e, ite_mul, hr]
  have hb : B S (e r) = r.b := by simp [B, e, ite_mul, hr]
  simp only [evQ, ha, hb] at h
  exact ⟨h.1, fun hs => h.2 ⟨r, hr, hs, by simp [e]⟩⟩

theorem rational_motzkin_transposition_iff (S : Finset (Row D)) :
    (¬ Feasible S ↔ DualCertificate S) ∧ (Feasible S ↔ FeasibleQ S) := by
  refine ⟨⟨fun hn => ?_, motzkin_sound S⟩,
    ⟨fun hf => primal_of_no_dual S (fun hd => motzkin_sound S hd hf),
      feasible_of_feasibleQ S⟩⟩
  by_contra hd
  exact hn (feasible_of_feasibleQ S (primal_of_no_dual S hd))

theorem dual_iff (S : Finset (Row D)) : DualCertificate S ↔ ¬ Feasible S :=
  (rational_motzkin_transposition_iff S).1.symm

lemma fits_insert (r : Row D) (S : Finset (Row D)) (x : D → ℝ) :
    Fits (insert r S) x ↔ r.holds x ∧ Fits S x := by
  simp only [Fits, mem_insert, forall_eq_or_imp]

-- Finite failure sets and the exact sensor bridge.

private lemma miss_two {I : Type} (s : Finset I) (p r t : I → Prop)
    (h : ∀ i ∈ s, p i → r i → t i) :
    (miss s t).card ≤ (miss s p).card + (miss s r).card := by
  refine le_trans (card_le_card ?_) (card_union_le (miss s p) (miss s r))
  intro i hi
  obtain ⟨hi, hn⟩ := mem_filter.mp hi
  by_cases hp : p i
  · exact mem_union.mpr (.inr (mem_filter.mpr
      ⟨hi, fun hr => hn (h i hi hp hr)⟩))
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, hp⟩))

private lemma agreement {I : Type} [Fintype I] (p : I → Prop) (n : ℕ) :
    (miss univ p).card ≤ n ↔
      ∃ G : Finset I, Fintype.card I ≤ G.card + n ∧ ∀ i ∈ G, p i := by
  let C := miss univ p
  have he := card_sdiff_add_card_eq_card
    (show C ⊆ (univ : Finset I) from subset_univ C)
  rw [card_univ] at he
  change C.card ≤ n ↔ _
  constructor
  · intro h
    refine ⟨univ \ C, by omega, fun i hi => ?_⟩
    by_contra hn
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, hn⟩)
  · rintro ⟨G, hg, hp⟩
    have hs : G ⊆ univ \ C := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i,
        fun hc => (mem_filter.mp hc).2 (hp i hi)⟩
    have hc := card_le_card hs
    omega

private lemma shrink {I : Type} (C : Finset I) : ∀ n ≤ C.card, ∃ t ⊆ C, t.card = n := by
  induction C using Finset.induction_on with
  | empty =>
    intro n hn
    rw [card_empty] at hn
    exact ⟨∅, Finset.Subset.refl _, by rw [card_empty]; omega⟩
  | @insert a C _ ih =>
    intro n hn
    have h1 := card_insert_le a C
    by_cases h : n ≤ C.card
    · obtain ⟨t, ht, hc⟩ := ih n h
      exact ⟨t, Finset.Subset.trans ht (subset_insert a C), hc⟩
    · exact ⟨insert a C, Finset.Subset.refl _, by omega⟩

private lemma mid_close (a b e : ℝ) (h : |a - b| ≤ 2 * e) :
    |(a + b) / 2 - a| ≤ e ∧ |(a + b) / 2 - b| ≤ e := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

variable {M : ℕ}


theorem sensor_bridge (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) (u v : D → ℝ) :
    (∃ y, Consistent_q h ε q u y ∧ Consistent_q h ε q v y) ↔
      (conflicts2eps h ε u v).card ≤ 2 * q := by
  constructor
  · rintro ⟨y, hu, hv⟩
    have hb := miss_two univ (clean h ε u y) (clean h ε v y)
      (agrees h ε u v) (by
        intro i _ hi hj
        obtain ⟨a, b⟩ := abs_le.mp hi
        obtain ⟨c, d⟩ := abs_le.mp hj
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    unfold Consistent_q at hu hv
    unfold conflicts2eps
    omega
  · intro hc
    obtain ⟨C1, h1, hc1⟩ := shrink (conflicts2eps h ε u v)
      (min q (conflicts2eps h ε u v).card) (min_le_right _ _)
    have hsd := card_sdiff_add_card_eq_card h1
    have hm (i : Fin M) (hi : ¬ agrees h ε u v i) : i ∈ conflicts2eps h ε u v :=
      mem_filter.mpr ⟨mem_univ i, hi⟩
    have e0 (i : Fin M) : (0 : ℝ) ≤ ε i := by exact_mod_cast hε i
    refine ⟨fun i => if i ∈ C1 then (h i).value u else if agrees h ε u v i
      then ((h i).value u + (h i).value v) / 2 else (h i).value v, ?_, ?_⟩
    · unfold Consistent_q
      refine le_trans (card_le_card ?_)
        (show (conflicts2eps h ε u v \ C1).card ≤ q by omega)
      intro i hi
      by_contra hx
      apply (mem_filter.mp hi).2
      simp only [clean]
      split_ifs with a1 a2
      · rw [sub_self, abs_zero]; exact e0 i
      · exact (mid_close _ _ _ a2).1
      · exact absurd (mem_sdiff.mpr ⟨hm i a2, a1⟩) hx
    · unfold Consistent_q
      refine le_trans (card_le_card ?_) (show C1.card ≤ q by omega)
      intro i hi
      by_contra hx
      apply (mem_filter.mp hi).2
      simp only [clean, if_neg hx]
      by_cases ha : agrees h ε u v i
      · rw [if_pos ha]
        exact (mid_close _ _ _ ha).2
      · rw [if_neg ha, sub_self, abs_zero]
        exact e0 i

-- Threshold rows.

lemma upper_holds (c : ℚ) (r : Row D) (x : D → ℝ) :
    (upper c r).holds x ↔ r.value x ≤ (c : ℝ) := by
  have hv : (upper c r).value x = (c : ℝ) - r.value x := by
    simp only [Row.value, upper, Rat.cast_neg, Rat.cast_sub, neg_mul, Finset.sum_neg_distrib]
    ring
  show OK (false = true) _ ↔ _
  rw [ok_false, hv, sub_nonneg]

lemma lower_holds (c : ℚ) (r : Row D) (x : D → ℝ) :
    (lower c r).holds x ↔ (c : ℝ) < r.value x := by
  have hv : (lower c r).value x = r.value x - (c : ℝ) := by
    simp only [Row.value, lower, Rat.cast_sub]; ring
  show OK (true = true) _ ↔ _
  rw [ok_true, hv, sub_pos]

lemma gap_holds (L H : Row D) (x : D → ℝ) :
    (gap L H).holds x ↔ H.value x < L.value x := by
  have hv : (gap L H).value x = L.value x - H.value x := by
    simp only [Row.value, gap, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]; ring
  show OK (true = true) _ ↔ _
  rw [ok_true, hv, sub_pos]

-- Paired systems on `D ⊕ D`.

lemma liftL_holds (r : Row D) (z : D ⊕ D → ℝ) :
    (liftL r).holds z ↔ r.holds (fun i => z (.inl i)) := by
  have hv : (liftL r).value z = r.value (fun i => z (.inl i)) := by
    simp only [Row.value, liftL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  show OK (r.strict = true) _ ↔ OK (r.strict = true) _
  rw [hv]

lemma liftR_holds (r : Row D) (z : D ⊕ D → ℝ) :
    (liftR r).holds z ↔ r.holds (fun i => z (.inr i)) := by
  have hv : (liftR r).value z = r.value (fun i => z (.inr i)) := by
    simp only [Row.value, liftR, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  show OK (r.strict = true) _ ↔ OK (r.strict = true) _
  rw [hv]

lemma agree_holds (r : Row D) (e : ℚ) (z : D ⊕ D → ℝ) :
    ((agreeHi r (2 * e)).holds z ∧ (agreeLo r (2 * e)).holds z) ↔
      |r.value (fun i => z (.inl i)) - r.value (fun i => z (.inr i))| ≤ 2 * (e : ℝ) := by
  have hH : (agreeHi r (2 * e)).value z = 2 * (e : ℝ) -
      (r.value (fun i => z (.inl i)) - r.value (fun i => z (.inr i))) := by
    simp only [Row.value, agreeHi, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
    push_cast; ring
  have hL : (agreeLo r (2 * e)).value z = 2 * (e : ℝ) +
      (r.value (fun i => z (.inl i)) - r.value (fun i => z (.inr i))) := by
    simp only [Row.value, agreeLo, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
    push_cast; ring
  show (OK (false = true) _ ∧ OK (false = true) _) ↔ _
  rw [ok_false, ok_false, hH, hL, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith


lemma fits_pair (U V : Finset (Row D)) (h : Fin M → Row D) (ε : Fin M → ℚ)
    (G : Finset (Fin M)) (z : D ⊕ D → ℝ) :
    Fits (pairSys U V h ε G) z ↔ Fits U (fun i => z (.inl i)) ∧
      Fits V (fun i => z (.inr i)) ∧
      ∀ i ∈ G, agrees h ε (fun j => z (.inl j)) (fun j => z (.inr j)) i := by
  unfold Fits pairSys
  constructor
  · intro hz
    refine ⟨fun r hr => (liftL_holds r z).mp (hz _ ?_),
      fun r hr => (liftR_holds r z).mp (hz _ ?_),
      fun i hi => (agree_holds (h i) (ε i) z).mp ⟨hz _ ?_, hz _ ?_⟩⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hr))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hr))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_insert_self _ _⟩)
    · exact mem_union_right _
        (mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem (mem_singleton_self _)⟩)
  · rintro ⟨hu, hv, hg⟩ r hr
    rcases mem_union.mp hr with hr | hr
    · rcases mem_union.mp hr with hr | hr
      · obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
        exact (liftL_holds s z).mpr (hu s hs)
      · obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
        exact (liftR_holds s z).mpr (hv s hs)
    · obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hr
      have hb := (agree_holds (h i) (ε i) z).mpr (hg i hi)
      rcases mem_insert.mp hr with rfl | hr
      · exact hb.1
      · rw [mem_singleton.mp hr]; exact hb.2

theorem pair_dual (U V : Finset (Row D)) (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (hε : ∀ i, 0 ≤ ε i) :
    (∀ G : Finset (Fin M), M ≤ G.card + 2 * q → DualCertificate (pairSys U V h ε G)) ↔
      ∀ (u v : D → ℝ) (y : Fin M → ℝ), Fits U u → Fits V v →
        Consistent_q h ε q u y → Consistent_q h ε q v y → False := by
  constructor
  · intro hd u v y hu hv hcu hcv
    have hc := (sensor_bridge h ε q hε u v).mp ⟨y, hcu, hcv⟩
    obtain ⟨G, hg, hG⟩ := (agreement (agrees h ε u v) (2 * q)).mp hc
    exact (dual_iff _).mp (hd G (by simpa only [Fintype.card_fin] using hg))
      ⟨Sum.elim u v, (fits_pair U V h ε G _).mpr ⟨hu, hv, hG⟩⟩
  · intro hn G hg
    rw [dual_iff]
    rintro ⟨z, hz⟩
    obtain ⟨hu, hv, ha⟩ := (fits_pair U V h ε G z).mp hz
    let u : D → ℝ := fun i => z (.inl i)
    let v : D → ℝ := fun i => z (.inr i)
    have hc : (conflicts2eps h ε u v).card ≤ 2 * q :=
      (agreement (agrees h ε u v) (2 * q)).mpr
        ⟨G, by simpa only [Fintype.card_fin] using hg, ha⟩
    obtain ⟨y, hcu, hcv⟩ := (sensor_bridge h ε q hε u v).mpr hc
    exact hn u v y hu hv hcu hcv

-- Corrected Theorem 2: guarded certificates.
variable {K : Type}


/-- Lemma 2.1: unconditional disjointness. -/
theorem cert_disjoint (P : K → Finset (Row D)) (L H : K → Row D) (h : Fin M → Row D)
    (ε : Fin M → ℚ) (q : ℕ) (τ : ℚ) (y : Fin M → ℝ) :
    ¬ (CertSafe P L H h ε q τ y ∧ CertViol P L H h ε q τ y) := by
  rintro ⟨⟨hw, ⟨k, x, hx, hc⟩, hs⟩, -, -, hv⟩
  linarith [hw k x hx, hs k x hx hc, hv k x hx hc]

/-- Lemma 2.2a: `WF` is Motzkin-checkable. -/
theorem wf_iff (P : K → Finset (Row D)) (L H : K → Row D) :
    WF P L H ↔ ∀ k, DualCertificate (wfSystem P L H k) := by
  unfold WF
  refine forall_congr' fun k => ?_
  rw [dual_iff]
  constructor
  · rintro hw ⟨x, hx⟩
    obtain ⟨hg, hp⟩ := (fits_insert _ _ _).mp hx
    exact absurd (hw x hp) (not_le.mpr ((gap_holds _ _ _).mp hg))
  · intro hn x hp
    by_contra hc
    exact hn ⟨x, (fits_insert _ _ _).mpr ⟨(gap_holds _ _ _).mpr (not_le.mp hc), hp⟩⟩

/-- Lemma 2.2b: `Live` via honest-channel sets of size `max 0 (M - q)`. -/
theorem live_iff (P : K → Finset (Row D)) (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ)
    (y : Fin M → ℝ) :
    Live P h ε q y ↔ ∃ (k : K) (x : D → ℝ) (G : Finset (Fin M)),
      G.card = M - q ∧ Fits (P k) x ∧ ∀ i ∈ G, clean h ε x y i := by
  constructor
  · rintro ⟨k, x, hx, hc⟩
    obtain ⟨G, hg, hG⟩ := (agreement (clean h ε x y) q).mp hc
    rw [Fintype.card_fin] at hg
    obtain ⟨G', h', hc'⟩ := shrink G (M - q) (by omega)
    exact ⟨k, x, G', hc', hx, fun i hi => hG i (h' hi)⟩
  · rintro ⟨k, x, G, hg, hx, hG⟩
    exact ⟨k, x, hx, (agreement (clean h ε x y) q).mpr
      ⟨G, by rw [Fintype.card_fin]; omega, hG⟩⟩

/-- Lemma 2.3: exact dual characterisation of guarded `q`-robust certification. -/
theorem qrobust_certified_iff (P : K → Finset (Row D)) (L H : K → Row D)
    (h : Fin M → Row D) (ε : Fin M → ℚ) (q : ℕ) (τ η : ℚ) (hε : ∀ i, 0 ≤ ε i) :
    QRobustCertified P L H h ε q τ η ↔
      (∀ k, DualCertificate (wfSystem P L H k)) ∧
      (∀ k j (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        DualCertificate (pairedSafeSys P H h ε τ η k j G)) ∧
      (∀ k j (G : Finset (Fin M)), M ≤ G.card + 2 * q →
        DualCertificate (pairedViolSys P L h ε τ η k j G)) := by
  constructor
  · rintro ⟨hw, hr⟩
    refine ⟨(wf_iff P L H).mp hw, fun k j => (pair_dual _ _ h ε q hε).mpr ?_,
      fun k j => (pair_dual _ _ h ε q hε).mpr ?_⟩
    · intro u v y hu hv hcu hcv
      obtain ⟨hs, hpu⟩ := (fits_insert _ _ _).mp hu
      obtain ⟨hb, hpv⟩ := (fits_insert _ _ _).mp hv
      have hc := (hr k u y hcu).1 ⟨hpu, (upper_holds _ _ _).mp hs⟩
      linarith [hc.2.2 j v hpv hcv, (lower_holds τ (H j) v).mp hb]
    · intro u v y hu hv hcu hcv
      obtain ⟨hs, hpu⟩ := (fits_insert _ _ _).mp hu
      obtain ⟨hb, hpv⟩ := (fits_insert _ _ _).mp hv
      have hc := (hr k u y hcu).2 ⟨hpu, (lower_holds _ _ _).mp hs⟩
      linarith [hc.2.2 j v hpv hcv, (upper_holds τ (L j) v).mp hb]
  · rintro ⟨hd, ds, dv⟩
    have hw : WF P L H := (wf_iff P L H).mpr hd
    refine ⟨hw, fun k x y hcx => ⟨?_, ?_⟩⟩
    · rintro ⟨hpx, hs⟩
      refine ⟨hw, ⟨k, x, hpx, hcx⟩, fun j v hpv hcv => ?_⟩
      by_contra hn
      exact (pair_dual _ _ h ε q hε).mp (ds k j) x v y
        ((fits_insert _ _ _).mpr ⟨(upper_holds _ _ _).mpr hs, hpx⟩)
        ((fits_insert _ _ _).mpr ⟨(lower_holds _ _ _).mpr (not_le.mp hn), hpv⟩) hcx hcv
    · rintro ⟨hpx, hs⟩
      refine ⟨hw, ⟨k, x, hpx, hcx⟩, fun j v hpv hcv => ?_⟩
      by_contra hn
      exact (pair_dual _ _ h ε q hε).mp (dv k j) x v y
        ((fits_insert _ _ _).mpr ⟨(lower_holds _ _ _).mpr hs, hpx⟩)
        ((fits_insert _ _ _).mpr ⟨(upper_holds _ _ _).mpr (not_lt.mp hn), hpv⟩) hcx hcv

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
        DualCertificate (pairedViolSys P L h ε τ η k j G))) :=
  ⟨sensor_bridge h ε q hε,
   cert_disjoint P L H h ε q τ,
   wf_iff P L H,
   live_iff P h ε q,
   qrobust_certified_iff P L H h ε q τ η hε⟩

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
  refine ⟨?_, ?_, ?_⟩
  · intro E I Y P s Θ q L H τ η T
    refine ⟨fun T₀ => ?_, fun hLH hr hs hv hreal => ?_⟩
    · rw [updated_eq_core, qRelax_eq_core, qRelax_eq_core]
      exact Core.reserve_update P s Θ q T₀
    · change (Core.Safe (qRelax P s Θ (q + 1)) H τ η).Nonempty at hs
      change (Core.Viol (qRelax P s Θ (q + 1)) L τ η).Nonempty at hv
      rw [qRelax_eq_core] at hr hs hv hreal ⊢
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

end

end PolyhedralThresholdCert

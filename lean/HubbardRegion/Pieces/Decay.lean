-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem no_zero_density {M q : ℝ → ℝ} {c C R : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hR : 0 < R)
    (hM : ∀ r ∈ Set.Ioc (0 : ℝ) R, c*r ≤ M r)
    (hstep : ∀ r ∈ Set.Ioc (0 : ℝ) R, M r ≤ C * q r * M (2*r)) :
    ¬ Tendsto q (𝓝[>] 0) (𝓝 0) := by
  intro hq
  have h4C : (0 : ℝ) < 4 * C := mul_pos (by norm_num) hC
  have hε : (0 : ℝ) < (4 * C)⁻¹ := inv_pos.mpr h4C
  have hmem : q ⁻¹' Set.Iic (4 * C)⁻¹ ∈ 𝓝[>] (0 : ℝ) :=
    tendsto_def.mp hq _ (Iic_mem_nhds hε)
  rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hmem with ⟨u, hu0, hu⟩
  have hu0' : (0 : ℝ) < u := Set.mem_Ioi.mp hu0
  let s : ℝ := min u R
  have hs0 : 0 < s := lt_min hu0' hR
  have hsu : s ≤ u := min_le_left u R
  have hsR : s ≤ R := min_le_right u R
  have hCqr : ∀ r ∈ Set.Ioc (0 : ℝ) s, C * q r ≤ 1 / 4 := by
    intro r hr
    have hr_u : r ∈ Set.Ioc (0 : ℝ) u := ⟨hr.1, hr.2.trans hsu⟩
    have hqr : q r ≤ (4 * C)⁻¹ := Set.mem_Iic.mp (Set.mem_preimage.mp (hu hr_u))
    calc C * q r
        ≤ C * (4 * C)⁻¹ := mul_le_mul_of_nonneg_left hqr hC.le
      _ = (1 / 4 : ℝ) * ((4 * C) * (4 * C)⁻¹) := by ring
      _ = (1 / 4 : ℝ) * 1 := by rw [mul_inv_cancel₀ h4C.ne']
      _ = 1 / 4 := mul_one _
  have iter : ∀ n : ℕ, M (s * (1 / 2 : ℝ) ^ n) ≤ (1 / 4 : ℝ) ^ n * M s := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      let r : ℝ := s * (1 / 2 : ℝ) ^ (n + 1)
      have hr0 : 0 < r := mul_pos hs0 (pow_pos (by norm_num) (n + 1))
      have hr_le_s : r ≤ s :=
        mul_le_of_le_one_right hs0.le (pow_le_one₀ (by norm_num) (by norm_num))
      have h2r_eq : 2 * r = s * (1 / 2 : ℝ) ^ n := by
        dsimp only [r]
        rw [pow_succ]
        ring
      have h2r_le_s : 2 * r ≤ s := by
        rw [h2r_eq]
        exact mul_le_of_le_one_right hs0.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hr_Ioc_s : r ∈ Set.Ioc (0 : ℝ) s := ⟨hr0, hr_le_s⟩
      have hr_Ioc_R : r ∈ Set.Ioc (0 : ℝ) R := ⟨hr0, hr_le_s.trans hsR⟩
      have h2r_pos : 0 < 2 * r := mul_pos (by norm_num) hr0
      have h2r_Ioc_R : 2 * r ∈ Set.Ioc (0 : ℝ) R := ⟨h2r_pos, h2r_le_s.trans hsR⟩
      have hM2r_nonneg : 0 ≤ M (2 * r) :=
        (mul_nonneg hc.le h2r_pos.le).trans (hM (2 * r) h2r_Ioc_R)
      calc M (s * (1 / 2 : ℝ) ^ (n + 1))
          = M r := rfl
        _ ≤ C * q r * M (2 * r) := hstep r hr_Ioc_R
        _ ≤ (1 / 4 : ℝ) * M (2 * r) :=
            mul_le_mul_of_nonneg_right (hCqr r hr_Ioc_s) hM2r_nonneg
        _ = (1 / 4 : ℝ) * M (s * (1 / 2 : ℝ) ^ n) := by rw [h2r_eq]
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * M s) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (n + 1) * M s := by rw [pow_succ']; ring
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n * (c * s) ≤ M s := by
    intro n
    let r : ℝ := s * (1 / 2 : ℝ) ^ n
    have hr0 : 0 < r := mul_pos hs0 (pow_pos (by norm_num) n)
    have hr_le_s : r ≤ s :=
      mul_le_of_le_one_right hs0.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hcr : c * r ≤ (1 / 4 : ℝ) ^ n * M s :=
      (hM r ⟨hr0, hr_le_s.trans hsR⟩).trans (iter n)
    have h42 : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    have h44 : (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc (2 : ℝ) ^ n * (c * s)
        = ((4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (c * s) := by rw [h42]
      _ = (4 : ℝ) ^ n * (c * r) := by dsimp only [r]; ring
      _ ≤ (4 : ℝ) ^ n * ((1 / 4 : ℝ) ^ n * M s) :=
          mul_le_mul_of_nonneg_left hcr (pow_nonneg (by norm_num) n)
      _ = ((4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) * M s := by ring
      _ = 1 * M s := by rw [h44]
      _ = M s := one_mul (M s)
  have hnat_lt_pow : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc ((n + 1 : ℕ) : ℝ)
          = (n : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        _ < (2 : ℝ) ^ n + (2 : ℝ) ^ n := add_lt_add_of_lt_of_le ih h1
        _ = (2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
  rcases exists_nat_gt (M s / (c * s)) with ⟨n, hn⟩
  have hcs_pos : 0 < c * s := mul_pos hc hs0
  have hMs_lt : M s < (2 : ℝ) ^ n * (c * s) :=
    ((div_lt_iff₀ hcs_pos).mp hn).trans
      (mul_lt_mul_of_pos_right (hnat_lt_pow n) hcs_pos)
  exact lt_irrefl (M s) (hMs_lt.trans_le (hbound n))

theorem density_phase {d : Dim} {A : Set (Space d)} (hA : NullMeasurableSet A volume) :
    ∀ᵐ x ∂volume, x ∉ A →
      Tendsto (fun r : ℝ => (volume (Metric.ball x (2*r) ∩ A)).toReal / r ^ d.toNat)
        (𝓝[>] 0) (𝓝 0) := by
  let B : Set (Space d) := toMeasurable volume A
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume A
  have hAB_sub : A ⊆ B := subset_toMeasurable volume A
  have hBA_ae : ∀ᵐ x ∂volume, x ∈ B → x ∈ A :=
    hA.toMeasurable_ae_eq.mono fun x hx hy => (show x ∈ B ↔ x ∈ A from Iff.of_eq hx).mp hy
  have hdens : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun r : ℝ => volume (B ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 (B.indicator 1 x)) :=
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure (Space d)) hB_meas
  have h2r : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have hmul2 := Filter.Tendsto.const_mul (2 : ℝ) hid
      rw [mul_zero] at hmul2
      exact hmul2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (Set.mem_Ioi.mp hr))
  let V : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos (volume : Measure (Space d)) (0 : Space d) zero_lt_one).ne'
      measure_ball_lt_top.ne
  let c_vol : ℝ := (2 : ℝ) ^ d.toNat * V
  have hc_vol_pos : 0 < c_vol := mul_pos (pow_pos (by norm_num) d.toNat) hV_pos
  filter_upwards [hBA_ae, hdens] with x hxBA hxdens
  intro hxA
  have hxB : x ∉ B := fun h => hxA (hxBA h)
  rw [Set.indicator_of_notMem hxB] at hxdens
  have hxdens2 :
      Tendsto (fun r : ℝ =>
          volume (B ∩ Metric.closedBall x (2 * r)) / volume (Metric.closedBall x (2 * r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
    hxdens.comp h2r
  have htoReal :
      Tendsto (fun r : ℝ =>
          (volume (B ∩ Metric.closedBall x (2 * r))).toReal /
            (volume (Metric.closedBall x (2 * r))).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hxdens2
    rw [ENNReal.toReal_zero] at hcomp
    exact Tendsto.congr (fun _ => ENNReal.toReal_div _ _) hcomp
  have hmul :
      Tendsto (fun r : ℝ =>
          c_vol * ((volume (B ∩ Metric.closedBall x (2 * r))).toReal /
            (volume (Metric.closedBall x (2 * r))).toReal))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h1 := Filter.Tendsto.const_mul c_vol htoReal
    rw [mul_zero] at h1
    exact h1
  have heq :
      (fun r : ℝ =>
          c_vol * ((volume (B ∩ Metric.closedBall x (2 * r))).toReal /
            (volume (Metric.closedBall x (2 * r))).toReal)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun r : ℝ => (volume (B ∩ Metric.closedBall x (2 * r))).toReal / r ^ d.toNat) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    have hvol_ball : (volume (Metric.closedBall x (2 * r))).toReal = c_vol * r ^ d.toNat := by
      have h1 := Measure.addHaar_real_closedBall (volume : Measure (Space d)) x
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr0.le)
      rw [measureReal_def, measureReal_def] at h1
      have hdim : Module.finrank ℝ (Space d) = d.toNat := finrank_euclideanSpace_fin
      rw [h1, hdim, mul_pow]
      dsimp only [c_vol, V]
      ring
    rw [hvol_ball, ← mul_div_assoc, mul_div_mul_left _ _ hc_vol_pos.ne']
  have hupper :
      Tendsto (fun r : ℝ => (volume (B ∩ Metric.closedBall x (2 * r))).toReal / r ^ d.toNat)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    Tendsto.congr' heq hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr0.le d.toNat)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := Set.mem_Ioi.mp hr
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr0.le d.toNat)
    refine ENNReal.toReal_mono ?_ (measure_mono ?_)
    · exact ((measure_mono Set.inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    · intro y hy
      exact ⟨hAB_sub hy.2, Metric.ball_subset_closedBall hy.1⟩

end Pieces
end HubbardRegion

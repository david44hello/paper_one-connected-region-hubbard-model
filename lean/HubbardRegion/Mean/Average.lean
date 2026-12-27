-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Monotone

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

lemma int_ball (hl : LocallyIntegrable v volume) (z : Space d) (r : ℝ) :
    IntegrableOn v (Metric.ball z r) volume :=
  (hl.integrableOn_isCompact (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall

lemma avg_sub (hl : LocallyIntegrable v volume) (hq : LocallyIntegrable q volume)
    (z : Space d) (r : ℝ) :
    avg (v - q) z r = avg v z r - avg q z r :=
  setAverage_sub (int_ball hl _ _) (int_ball hq _ _)

lemma avg_const (z : Space d) (hr : 0 < r) (c : ℝ) : avg (fun _ => c) z r = c :=
  setAverage_const (Metric.measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne c

lemma avg_le (hl : LocallyIntegrable v volume) (hq : LocallyIntegrable q volume)
    (h : v ≤ᵐ[volume.restrict (Metric.ball z r)] q) : avg v z r ≤ avg q z r := by
  rw [avg,avg,setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (int_ball hl z r) (int_ball hq z r) h)
    (by positivity)

lemma avg_limit (hq : Continuous q) (z : Space d) :
    Tendsto (avg q z) (𝓝[>] 0) (𝓝 (q z)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨b,hb,hb'⟩ := exists_between ha
    obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp ((hq.tendsto z).eventually_const_lt hb')
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    have he : ∀ᵐ y ∂volume.restrict (Metric.ball z r), b ≤ q y :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hy =>
        le_of_lt (hh (Metric.ball_subset_ball hr.2.le hy))
    exact hb.trans_le ((avg_const z hr.1 b).symm.trans_le
      (avg_le continuous_const.locallyIntegrable hq.locallyIntegrable he))
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp ((hq.tendsto z).eventually_lt_const ha)
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  have he : ∀ᵐ y ∂volume.restrict (Metric.ball z r), q y ≤ a :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hy =>
      le_of_lt (hh (Metric.ball_subset_ball hr.2.le hy))
  exact lt_of_le_of_lt ((avg_le hq.locallyIntegrable continuous_const.locallyIntegrable he
    ).trans_eq (avg_const z hr.1 a)) ha'

lemma sphere_null (z : Space d) (hr : 0 < r) :
    ∀ᵐ x ∂volume, dist x z ≠ r := by
  rw [ae_iff]
  simpa using! Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space d)) z hr.ne'

lemma avg_ae (hl : LocallyIntegrable v volume) :
    ∀ᵐ z ∂volume, Tendsto (avg v z) (𝓝[>] 0) (𝓝 (v z)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hl 1] with z hz
  have ht := hz (fun _ : ℝ => z) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using (show 0 < r from hr).le))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : Metric.closedBall z r =ᵐ[volume] Metric.ball z r := by
    filter_upwards [sphere_null z hr] with x hx
    apply propext
    rw [Metric.mem_closedBall,Metric.mem_ball]
    exact ⟨fun h => lt_of_le_of_ne h hx,fun h => h.le⟩
  change (⨍ x in Metric.closedBall z r, v x) = avg v z r
  rw [avg,Measure.restrict_congr_set he]

end Mean

end HubbardRegion

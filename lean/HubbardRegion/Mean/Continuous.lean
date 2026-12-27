-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Average

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

lemma avg_continuous (hl : LocallyIntegrable v volume) (hr : 0 < r) :
    Continuous (fun z => avg v z r) := by
  rw [continuous_iff_continuousAt]
  intro z
  simp_rw [ContinuousAt,avg_formula _ _ hr,← integral_indicator Metric.isOpen_ball.measurableSet]
  refine Tendsto.const_mul _ (Tendsto.const_mul _ ?_)
  let B := Metric.closedBall z (r+1)
  have hb := (hl.integrableOn_isCompact (isCompact_closedBall z (r+1))).norm
  have hi : Integrable (B.indicator (fun x => ‖v x‖)) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hb
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun _ =>
    hl.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet) ?_ hi ?_
  · filter_upwards [Metric.ball_mem_nhds z one_pos] with y hy
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.ball y r
    · have hm : x ∈ B := Metric.mem_closedBall.mpr
        ((dist_triangle x y z).trans (add_le_add (Metric.mem_ball.mp hx).le (Metric.mem_ball.mp hy).le))
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hm]
    rw [Set.indicator_of_notMem hx,norm_zero]
    exact Set.indicator_nonneg (fun x _ => norm_nonneg _) x
  filter_upwards [sphere_null z hr] with x hx
  have hc : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
  apply tendsto_const_nhds.congr'
  rcases hx.lt_or_gt with h|h
  · filter_upwards [(hc.tendsto z).eventually_lt_const h] with y hy
    rw [Set.indicator_of_mem (Metric.mem_ball.mpr h),Set.indicator_of_mem (Metric.mem_ball.mpr hy)]
  filter_upwards [(hc.tendsto z).eventually_const_lt h] with y hy
  rw [Set.indicator_of_notMem (mt Metric.mem_ball.mp h.not_gt),
    Set.indicator_of_notMem (mt Metric.mem_ball.mp hy.not_gt)]

lemma small_balls (ho : IsOpen U) (hz : z ∈ U) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ Metric.closedBall z s ⊆ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact ⟨hs.1,(Metric.closedBall_subset_ball hs.2).trans h⟩

end Mean

end HubbardRegion

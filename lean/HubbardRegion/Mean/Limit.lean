-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Distribution

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

lemma approx_limit {t : ℝ} (ht : 0 < t) : Tendsto (fun n => approx n t) atTop (𝓝 1) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have he := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hh).neg
  simp only [Function.comp_def,neg_zero,Real.exp_zero] at he
  apply he.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  simp [approx,expNegInvGlue,hn.not_ge]

lemma approx_bound (n : ℕ) (t : ℝ) : ‖approx n t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ approx n t from expNegInvGlue.nonneg _),approx,expNegInvGlue]
  split
  · exact zero_le_one
  · rename_i hn
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hn)))

lemma mean_limit (hl : LocallyIntegrable v volume) (hr : 0 < r) (z : Space d) :
    Tendsto (fun n => weighted_mean n v z r) atTop
      (𝓝 ((r^d.toNat)⁻¹ * ∫ x in Metric.ball z r, v x)) := by
  have he (n : ℕ) : weighted_mean n v z r = (r^d.toNat)⁻¹ *
      ∫ x in Metric.ball z r, approx n (Radial.arg z r x) * v x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,← integral_const_mul]
    · simp only [weighted_mean,ker,mul_assoc]
    · intro x hx
      rw [Metric.mem_ball,dist_eq_norm,not_lt] at hx
      rw [approx_zero n (Radial.arg_nonpos hr hx),zero_mul]
  simp_rw [he]
  apply Tendsto.const_mul
  have hi := (hl.integrableOn_isCompact (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall
  refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖) (fun n =>
    (((approx_smooth n).continuous.comp (Radial.arg_smooth z r).continuous).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)) hi.norm ?_ ?_
  · exact fun n => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (approx_bound _ _)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have ht : 0 < Radial.arg z r x := by
    rw [Metric.mem_ball,dist_eq_norm] at hx
    rw [Radial.arg,sub_pos,div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)
  simpa using (approx_limit ht).mul_const (v x)

end Mean

end HubbardRegion

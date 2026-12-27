-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem secant_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f)
    {x : ℕ → E} {y : E} (hx : Tendsto x atTop (𝓝 y))
    (v : E) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => k n • (f (x n + (k n)⁻¹ • v) - f (x n)))
      atTop (𝓝 (fderiv ℝ f y v)) := by
  have h₁ : Tendsto (fun n => x n + (k n)⁻¹ • v) atTop (𝓝 y) := by
    simpa using (hx.add (hk.inv_tendsto_atTop.smul_const v))
  have h₂ := (hf.hasStrictFDerivAt (x := y) one_ne_zero).isLittleO.comp_tendsto
    (h₁.prodMk_nhds hx)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ‖v‖+1 := by positivity
  filter_upwards [h₂.bound (div_pos he hp),hk.eventually (eventually_gt_atTop 0)] with n hn hk'
  simp only [Function.comp_apply,add_sub_cancel_left,map_smul] at hn
  rw [dist_eq_norm,show fderiv ℝ f y v =
      k n • ((k n)⁻¹ • fderiv ℝ f y v) from (smul_inv_smul₀ hk'.ne' _).symm,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk']
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn hk'.le) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hk']
  field_simp
  linarith

end Pieces

end HubbardRegion

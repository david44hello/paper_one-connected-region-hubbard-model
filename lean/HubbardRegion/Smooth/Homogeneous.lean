-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Smooth

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma derivative_scale {f : E → V}
    (h : ∀ (x : E) (r : ℝ), r ≠ 0 → f (r • x) = r • f x)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x)
    {x : E} (hx : x ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    fderiv ℝ f (r • x) = fderiv ℝ f x := by
  have h₁ := (hd _ (smul_ne_zero hr hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  have h₂ := (hd _ hx).hasFDerivAt.const_smul r
  have heq : f ∘ (fun y : E => r • y) = fun y => r • f y := funext fun y => h y r hr
  simp only [heq] at h₁
  have hh := h₁.unique h₂
  ext v
  have hv := DFunLike.congr_fun hh v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hv
  simpa only [inv_smul_smul₀ hr] using congrArg (fun z : V => r⁻¹ • z) hv

lemma bounded_derivative [FiniteDimensional ℝ E] {f : E → V}
    (h : ∀ (x : E) (r : ℝ), r ≠ 0 → f (r • x) = r • f x)
    (hs : ContDiffOn ℝ ∞ f ({0}ᶜ : Set E)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : E, x ≠ 0 → ‖fderiv ℝ f x‖ ≤ M := by
  have hd (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x :=
    hs.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hc : ContinuousOn (fderiv ℝ f) (Metric.sphere (0 : E) 1) := by
    intro x hx
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    exact ((hd x hn).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,fun x hx => ?_⟩
  have hn := norm_ne_zero_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,
      abs_norm,inv_mul_cancel₀ hn]
  have he := hC _ hu
  rw [derivative_scale h (fun y hy => (hd y hy).differentiableAt (by simp)) hx
    (inv_ne_zero hn)] at he
  linarith [le_abs_self C]

end Smooth

end HubbardRegion

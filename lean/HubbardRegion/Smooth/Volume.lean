-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Activity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable {S : ℕ → Field d X j} {b : X → ℝ} {x : X}

lemma volume_tendsto (hf : Competitor D F) (hfast : ∀ᵐ x ∂D.vol, Fast S F b x)
    (hb : MemLp b 2 D.vol) (hm : ∀ n, MeasurableSet (active S n)) :
    Tendsto (fun n => D.vol.real (active S n)) atTop (𝓝 (D.vol.real (phase F))) := by
  let one := fun _ : X => (1:ℝ)
  let f := fun n => (active S n).indicator one
  let g := (phase F).indicator one
  have hg : Integrable g D.vol := (integrable_indicator_iff₀ (phase_nullMeasurable hf.1.1)).mpr
    (integrableOn_const hf.2.1)
  have hi : Integrable (fun x => g x + (j:ℝ)*‖b x‖^2) D.vol :=
    hg.add ((hb.integrable_norm_pow (p := 2) (by decide)).const_mul _)
  have hlim : Tendsto (fun n => ∫ x, f n x ∂D.vol) atTop (𝓝 (∫ x, g x ∂D.vol)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      aestronglyMeasurable_const.indicator (hm n)) hi ?_ ?_
    · intro n
      filter_upwards [hfast] with x hx
      by_cases hph : x ∈ phase F
      · simp only [g,f,one,Set.indicator_of_mem hph]
        by_cases ha : x ∈ active S n
        · rw [Set.indicator_of_mem ha, norm_one]
          exact le_add_of_nonneg_right (by positivity)
        rw [Set.indicator_of_notMem ha,norm_zero]
        positivity
      · simp only [g,f,one,Set.indicator_of_notMem hph,zero_add]
        by_cases ha : x ∈ active S n
        · rw [Set.indicator_of_mem ha,norm_one,Real.norm_eq_abs,sq_abs]
          exact hx.active_bound hph ha
        rw [Set.indicator_of_notMem ha,norm_zero]
        positivity
    · filter_upwards [hfast,hf.1.2.2] with x hx hr
      apply tendsto_const_nhds.congr'
      by_cases hph : x ∈ phase F
      · filter_upwards [hx.inside hph hr] with n hn
        rw [show g x = 1 from Set.indicator_of_mem hph one,
          show f n x = 1 from Set.indicator_of_mem hn one]
      · filter_upwards [hx.outside hph] with n hn
        rw [show g x = 0 from Set.indicator_of_notMem hph one,
          show f n x = 0 from Set.indicator_of_notMem hn one]
  simpa only [f,g,one,integral_indicator₀ (phase_nullMeasurable hf.1.1),
    integral_indicator (hm _),setIntegral_const,smul_eq_mul,mul_one] using hlim

end Smooth

end HubbardRegion

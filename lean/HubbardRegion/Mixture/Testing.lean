-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Law
public import HubbardRegion.Discrete.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Mixture
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [T2Space X] {μ : Measure X} {f : ℕ → X → ℝ} {u : X → ℝ}

omit [T2Space X] in
lemma integrate_test (hf : ∀ n, Integrable (f n) μ)
    (hl : Tendsto (fun n => eLpNorm (f n - u) 1 μ) atTop (𝓝 0)) (g : C(X,ℝ)) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, u x * g x ∂μ)) := by
  have hg : MemLp g ∞ μ :=
    memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => (hf n).mul_bdd
    g.continuous.aestronglyMeasurable (Eventually.of_forall fun x => g.norm_coe_le_norm x)) ?_
  have ht := ENNReal.Tendsto.mul_const hl (Or.inr hg.eLpNorm_ne_top)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  have he : (fun x => f n x * g x) - (fun x => u x * g x) = (f n - u) • (⇑g) := by
    funext x
    simp [sub_mul]
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)

omit [T2Space X] in
lemma set_test [IsFiniteMeasure μ] {A : ℕ → Set X} {B : Set X}
    (ha : ∀ n, NullMeasurableSet (A n) μ) (hb : NullMeasurableSet B μ)
    (hl : Tendsto (fun n => μ (symmDiff (A n) B)) atTop (𝓝 0)) (g : C(X,ℝ)) :
    Tendsto (fun n => ∫ x in (A n)ᶜ, g x ∂μ) atTop (𝓝 (∫ x in Bᶜ, g x ∂μ)) := by
  have hi : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rw [ENNReal.toReal_zero] at ht
  have hlim := ht.mul_const ‖g‖
  rw [zero_mul] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have hm : NullMeasurableSet (symmDiff (A n) B) μ :=
    ((ha n).diff hb).union (hb.diff (ha n))
  have hconst := (integrable_const (μ := μ) ‖g‖).indicator₀ hm
  have he : (μ (symmDiff (A n) B)).toReal * ‖g‖ =
      ∫ x, (symmDiff (A n) B).indicator (fun _ => ‖g‖) x ∂μ := by
    rw [integral_indicator₀ hm,setIntegral_const,smul_eq_mul]
    rfl
  simp only [Function.comp_apply]
  rw [he,← integral_indicator₀ (ha n).compl,← integral_indicator₀ hb.compl,
    ← integral_sub (hi.indicator₀ (ha n).compl) (hi.indicator₀ hb.compl)]
  refine norm_integral_le_of_norm_le hconst (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A n <;> by_cases hy : x ∈ B <;>
    simp [Set.indicator,Set.mem_symmDiff,hx,hy] <;> exact g.norm_coe_le_norm x

end Mixture

end HubbardRegion

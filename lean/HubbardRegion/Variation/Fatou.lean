-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Variation
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma fatou_bound {f : ℕ → X → ℝ} {g : X → ℝ} {c : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, ∫ x, f n x ∂μ ≤ c) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have hc : 0 ≤ c := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  have hz : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.mpr hn,hl] with x hx hx'
    exact ge_of_tendsto hx' (Eventually.of_forall hx)
  have hm := (aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hi n).aemeasurable) hl).aestronglyMeasurable
  have hle : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal c := by
    refine le_trans ?_ ((lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n x => ENNReal.ofReal (f n x))
      (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.ge
    · refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      refine Eventually.of_forall fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
      exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hz).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hz hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)

lemma fatou_mixed {f : ℕ → X → ℝ} {p g : X → ℝ} {c : ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hp : Integrable p μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, -|p x| ≤ f n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x + p x)))
    (hb : ∀ n, ∫ x, f n x ∂μ ≤ c) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ -(∫ x, p x ∂μ) + c := by
  have hnn (n) : 0 ≤ᵐ[μ] fun x => f n x + |p x| := by
    filter_upwards [hn n] with x hx
    exact neg_le_iff_add_nonneg.mp hx
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x + |p x|) atTop (𝓝 (g x + p x + |p x|)) :=
    hl.mono fun x hx => hx.add_const _
  have hle (n) : (∫ x, f n x + |p x| ∂μ) ≤ c + ∫ x, |p x| ∂μ := by
    rw [integral_add (hi n) hp.abs]
    exact add_le_add_left (hb n) _
  obtain ⟨hi',h⟩ := fatou_bound (fun n => (hi n).add hp.abs) hnn ht hle
  have hg : Integrable g μ := by
    simpa only [Pi.sub_apply,Pi.add_apply,add_sub_cancel_right] using
      (show Integrable (fun x => g x + p x + |p x| - |p x| - p x) μ from
        (hi'.sub hp.abs).sub hp)
  have hgp : Integrable (fun x => g x + p x) μ := hg.add hp
  rw [integral_add hgp hp.abs,integral_add hg hp] at h
  exact ⟨hg, by linarith only [h]⟩

end Variation

end HubbardRegion

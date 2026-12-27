-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

lemma ball_average {X : Type} [MeasurableSpace X] [AddCommGroup X] [MeasurableAdd₂ X]
    [MeasurableNeg X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Measure.IsAddRightInvariant μ] {U : Set X} (hu : MeasurableSet U)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : X, a ≤ (ν {y | x - y ∈ U}).toReal) :
    a * (μ Set.univ).toReal ≤ (μ U).toReal * (ν Set.univ).toReal := by
  let S := {xy : X × X | xy.1 - xy.2 ∈ U}
  have hs : MeasurableSet S := (measurable_fst.sub measurable_snd) hu
  have hl : ENNReal.ofReal a * μ Set.univ ≤ μ.prod ν S := by
    rw [Measure.prod_apply hs,← lintegral_const]
    refine lintegral_mono fun x => ?_
    exact (ENNReal.ofReal_le_ofReal (h x)).trans ENNReal.ofReal_toReal_le
  have he (y : X) : μ ((fun x => (x, y)) ⁻¹' S) = μ U :=
    (measurePreserving_sub_right μ y).measure_preimage hu.nullMeasurableSet
  rw [Measure.prod_apply_symm hs] at hl
  simp_rw [he,lintegral_const] at hl
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ U)
    (measure_ne_top ν Set.univ)) hl
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_mul] at ht

end Pieces

end HubbardRegion

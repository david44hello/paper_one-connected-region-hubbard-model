-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.LocalMean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Radial
open Variation Growth Contact Closure
variable {d : Dim} {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] {D : Geometry d X} [IsLocallyFiniteMeasure D.vol]
  {u : X → ℝ} {du : Fin d.toNat → X → ℝ} {s r R Λ : ℝ}

omit [T2Space X] [IsLocallyFiniteMeasure D.vol] in
lemma integral_lift (hd : Atlas D R) (hu : MemLp u 2 D.vol) (y : Space d) (hr : r ≤ R) :
    (∫ x in localBall D y r, u x ∂D.vol) = ∫ x in Metric.ball y r, u (D.cover x) := by
  obtain ⟨U,hU,hb⟩ := hd.around y
  have ht := (Metric.ball_subset_ball hr).trans hb
  rw [← integral_indicator (hU.measurable y r),← integral_indicator Metric.isOpen_ball.measurableSet]
  apply transport hU.chart (hu.aestronglyMeasurable.indicator (hU.measurable y r))
  · intro x hx
    by_cases hm : x ∈ Metric.ball y r
    · simp [hm,show D.cover x ∈ localBall D y r from ⟨x,hm,rfl⟩]
    have h : D.cover x ∉ localBall D y r := by
      rintro ⟨z,hz,he⟩
      exact hm (hU.inj (ht hz) hx he ▸ hz)
    simp [h,hm]
  · intro x hx
    exact Set.indicator_of_notMem (fun hy => hx (ht hy)) _

omit [T2Space X] [IsLocallyFiniteMeasure D.vol] [OpensMeasurableSpace X] in
lemma same_ball (hd : Atlas D R) {p q : Space d} (he : D.cover p = D.cover q) (r : ℝ) :
    localBall D p r = localBall D q r := by
  have hsub {y z : Space d} (h : D.cover y = D.cover z) : localBall D y r ⊆ localBall D z r := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x+(z-y),?_,hd.shift y z h x⟩
    rwa [Metric.mem_ball,dist_eq_norm,show x+(z-y)-z=x-y by abel,← dist_eq_norm,← Metric.mem_ball]
  exact Set.Subset.antisymm (hsub he) (hsub he.symm)

variable {l : Period}

lemma section_preserving (d : Dim) (l : Period) :
    MeasurePreserving (Pieces.torusSec d l) (periodic d l).vol
      (volume.restrict (Pieces.halfCell d l 0)) := by
  have h := Pieces.measurePreserving_halfCell d l 0
  refine ⟨Pieces.measurable_torusSec d l,?_⟩
  rw [← h.map_eq,Measure.map_map (Pieces.measurable_torusSec d l) h.measurable]
  have he : Pieces.torusSec d l ∘ (periodic d l).cover =ᵐ[volume.restrict (Pieces.halfCell d l 0)] id :=
    (ae_restrict_mem (Pieces.measurableSet_halfCell d l 0)).mono fun _ hx => Pieces.torusSec_cover d l hx
  rw [Measure.map_congr he,Measure.map_id]

end Radial

end HubbardRegion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Bound
public import HubbardRegion.Closed.Scalar
public import HubbardRegion.Closed.Charts

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {U : Set (Space d)}
  {D : Geometry d X} {F : Field d X j}

lemma vanish_of_components (h : ∀ i a, ∀ᵐ x ∂D.vol, F.value i x = 0 → F.grad i a x = 0) :
    Vanish D.vol F := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  intro hz i a
  exact hx i a (zero_off_phase F hz i)

lemma closed_chart (hc : Chart D U) : Closedness D j (SobolevTuple D) := by
  apply closedness
  intro G hG
  refine ⟨⟨fun i => (hG i).1, fun i a => ((hG i).2 a).1⟩, vanish_of_components ?_⟩
  exact fun i a => chart_zero hc (hG i).1 ((hG i).2 a).1
    (interior_zero hc.1 (lift_interior hc hG) i a)

lemma closed_interior (hU : IsOpen U) :
    Closedness (d := d) ⟨volume.restrict U, id⟩ j (InteriorH1 U) := by
  apply closedness
  intro G hG
  refine ⟨⟨fun i => (hG i).1, fun i a => ((hG i).2 a).1⟩, ?_⟩
  exact vanish_of_components (D := ⟨volume.restrict U, id⟩) (interior_zero hU hG)

end Closure

/-- Lemma 2.4 on Euclidean space, every flat torus, and every open ball.
The quadratic estimate compares all derivatives with fixed limit tests. -/
theorem lemma_2_4 (d : Dim) (j : ℕ) : closureClaims d j :=
  ⟨Closure.closed_chart Closure.chart_whole,
    fun l => Closure.closed_chart (Closure.chart_periodic d l),
    fun _ _ _ => Closure.closed_interior Metric.isOpen_ball⟩

end HubbardRegion

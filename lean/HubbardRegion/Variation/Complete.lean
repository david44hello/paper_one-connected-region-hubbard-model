-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.TorusMean
public import HubbardRegion.Variation.Scalar

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


theorem mean_estimates (d : Dim) : MeanEstimates d := by
  intro j _
  constructor
  · obtain ⟨F,_,he⟩ := box_attained d j 1 le_rfl
    exact Radial.weak_mean_whole d _ _ (by positivity) ((energy_nonneg _ F).trans_eq he)
  · intro l
    obtain ⟨F,hf⟩ := torus_attained d j l
    exact Radial.weak_mean_torus d l _ _ (by positivity) ((energy_nonneg _ F).trans_eq hf.2)

/-- Lemmas 2.2 and 2.3, simultaneously for whole space, boxes and tori. -/
theorem regularity_estimates (d : Dim) (j : ℕ) (hj : 1 ≤ j) : RegularityEstimates d j :=
  (regularity_from_mean d (mean_estimates d) j hj).1

theorem lemma_2_5 (d : Dim) (j : ℕ) (hj : 1 ≤ j) :
    Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j :=
  lemma_2_5_of_regularity d j hj (regularity_estimates d j hj)

theorem lemma_2_7_of_half_space (d : Dim) (j : ℕ) (hj : 1 ≤ j) (hh : HalfSpaceLimit d) :
    ContactLimit (whole d) j (fun _ => True) ∧
      ∀ l : Period, ContactLimit (periodic d l) j (fun r => r < l.val / 4) :=
  lemma_2_7_of_regularity d j hj (regularity_estimates d j hj) hh

theorem theorem_1_2_of_half_space (d : Dim) (hh : HalfSpaceLimit d) : ConnectedTheorem d :=
  connected_from_regularity d hh (regularity_estimates d)

end HubbardRegion

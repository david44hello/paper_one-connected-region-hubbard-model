-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Theorem
public import HubbardRegion.Pieces.SobolevProduct

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Variation

def MeanEstimates (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → WeakMean (whole d) j (boxCost d j 1) 1 ∧
    ∀ l, WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))

theorem regularity_from_mean (d : Dim) (h : MeanEstimates d) (j : ℕ) (hj : 1 ≤ j) :
    RegularityEstimates d j ∧ Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j :=
  regularity_and_existence d j hj (Pieces.regularized_product d).1 (h j hj).1
    (fun l => ⟨(Pieces.regularized_product d).2 l,(h j hj).2 l⟩)

theorem connected_from_mean_and_half_space (d : Dim)
    (hm : MeanEstimates d) (hh : HalfSpaceLimit d) : ConnectedTheorem d :=
  connected_from_regularity d hh (fun j hj => (regularity_from_mean d hm j hj).1)

theorem section_two_from_mean_and_half_space (d : Dim)
    (hm : MeanEstimates d) (hh : HalfSpaceLimit d) : SectionTwo d :=
  section_two_of_scalar_inputs d hh (Pieces.regularized_product d).1
    (Pieces.regularized_product d).2 hm

end HubbardRegion

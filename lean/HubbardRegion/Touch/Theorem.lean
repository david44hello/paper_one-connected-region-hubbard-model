-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Improvement

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Variation

/-- Connectedness of every minimizer and strict binding. We only use the
regularity, attainment and scalar limit parts of Section 2. -/
theorem connected_from_regularity (d : Dim) (hh : HalfSpaceLimit d)
    (hr : ∀ j : ℕ, 1 ≤ j → RegularityEstimates d j) : ConnectedTheorem d :=
  Touch.connected_from_contact d (Touch.excludes_tangent d)
    (fun j hj => lemma_2_5_of_regularity d j hj (hr j hj))
    (fun j hj => contact_from_regularity d j hj (hr j hj) hh)

theorem theorem_1_2_of_scalar_inputs (d : Dim) (hh : HalfSpaceLimit d)
    (hprod : ProductRule (whole d)) (hper : ∀ l, ProductRule (periodic d l))
    (hmean : ∀ j : ℕ, 1 ≤ j → WeakMean (whole d) j (boxCost d j 1) 1 ∧
      ∀ l, WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))) :
    ConnectedTheorem d :=
  connected_from_regularity d hh (fun j hj => (regularity_and_existence d j hj hprod
    (hmean j hj).1 (fun l => ⟨hper l,(hmean j hj).2 l⟩)).1)

end HubbardRegion

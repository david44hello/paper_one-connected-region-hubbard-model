-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Result
public import HubbardRegion.Pieces.RellichTorus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


theorem torus_attained (d : Dim) (j : ℕ) (l : Period) :
    Attained (periodic d l) j :=
  Direct.torus_minimizer d l j (Pieces.torus_rellich d l)

/-- Lemma 2.5 given precisely the two preceding regularity estimates
of Lemmas 2.2 and 2.3. Both compactness inputs are discharged. -/
theorem lemma_2_5_of_regularity (d : Dim) (j : ℕ) (hj : 1 ≤ j) (hr : RegularityEstimates d j) :
    Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j :=
  existence_from_regularity_and_periodic_compactness d j hj hr (Pieces.torus_rellich d)

end HubbardRegion

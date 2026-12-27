-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Tight
public import HubbardRegion.Pieces.Decay

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Density

theorem decay : Decay := by
  intro M q c C R hc hC hR hM hstep
  exact Pieces.no_zero_density hc hC hR hM hstep

theorem zero (d : Dim) : DensityZero d := fun _ hA => Pieces.density_phase hA

end Density

/-- Whole-space part of Lemma 2.5 given Lemmas 2.2 and 2.3. -/
theorem whole_existence (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hm : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j)) : Existence (whole d) j :=
  ⟨whole_attained d j hj hm hg, fun F hf =>
    ⟨Density.support_compact d j hm hg F hf,
      Density.support_null (Density.euclidean d) (Density.zero d) Density.decay
        one_pos hm hg (Or.inl hf) hf.1.1.1⟩⟩

theorem existence_from_regularity_and_periodic_compactness (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hr : RegularityEstimates d j)
    (ht : ∀ l, RellichOn (periodic d l) Set.univ) :
    Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j :=
  Density.existence_of_regularity d j hj (Density.zero d) Density.decay
    (Density.compact_from_thick d j) ht hr

end HubbardRegion

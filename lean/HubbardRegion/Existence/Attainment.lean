-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Whole
public import HubbardRegion.Pieces.RellichCube

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


theorem box_attained (d : Dim) (j : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ F, boxClass d j M F ∧ energy (whole d) F = boxCost d j M :=
  Direct.box_minimizer d j M hM (Pieces.cube_rellich d M hM)

theorem whole_attained (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hm : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j)) :
    Attained (whole d) j :=
  Direct.whole_minimizer hj (Pieces.cube_rellich d) hm hg

end HubbardRegion

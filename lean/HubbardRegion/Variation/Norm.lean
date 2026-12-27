-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.NormChain
public import HubbardRegion.Variation.Subsolution

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


theorem norm_rule_whole (d : Dim) (j : ℕ) : Variation.NormRule (whole d) j :=
  Pieces.magnitude_chain d j

end HubbardRegion

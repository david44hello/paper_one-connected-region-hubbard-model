-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Surface
public import HubbardRegion.Size.Bounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


/-- Lemma 3.3. The sharp bulk and surface estimates follow by dilation
from the many-hole lattice bounds, using the orbital trial construction
on each selected subfamily. -/
theorem lemma_3_3 (d : Dim) : SurfaceLower d := by
  obtain ⟨_,_,h⟩ := Size.energy_bounds d
  exact h.lower

end HubbardRegion

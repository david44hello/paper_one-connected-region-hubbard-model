-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Surface
public import HubbardRegion.Size.Almost

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


/-- Lemmas 3.2, 3.4 and 3.5 with one set of constants for both geometries
and every positive hole count. -/
theorem lemmas_3_2_3_4_3_5 (d : Dim) : GeometricEstimates d := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact Size.geometry_of_bounds hb

/-- Proposition 3.1. -/
theorem proposition_3_1 (d : Dim) : ∃ C, 0 < C ∧ ContinuumSize d C := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact Size.continuum_of_bounds hb

/-- Lemma 3.6, including convergence in measure of the phases. -/
theorem lemma_3_6 (d : Dim) (j : ℕ) (hj : 1 ≤ j) : CompactModuloTranslation d j := by
  obtain ⟨_,_,hb⟩ := Size.energy_bounds d
  exact Size.compact_of_bounds hb hj

end HubbardRegion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

def unitPeriod : Period := ⟨1, one_pos⟩

def spinUp : Spinor := EuclideanSpace.single 0 1

def filled (d : Dim) : Field d (Torus d unitPeriod) 1 where
  value _ _ := spinUp
  grad _ _ _ := 0

theorem spinUp_norm : ‖spinUp‖ = 1 := by
  simp [spinUp]

theorem filled_phase (d : Dim) : phase (filled d) = Set.univ := by
  ext x
  simp [phase, density, filled, spinUp_norm]

theorem unit_volume (d : Dim) : (periodic d unitPeriod).vol Set.univ = 1 := by
  rw [volume_periodic]
  simp [unitPeriod]

/-- The constant spin-up state on a unit torus has one particle and zero kinetic energy. -/
theorem filled_witness (d : Dim) :
    Competitor (periodic d unitPeriod) (filled d) ∧
    kinetic (periodic d unitPeriod) (filled d) = 0 ∧
    energy (periodic d unitPeriod) (filled d) = exchangeDensity d.toNat := by
  let : IsProbabilityMeasure (periodic d unitPeriod).vol := ⟨unit_volume d⟩
  have hz : kineticDensity (filled d) = 0 := by
    funext x
    simp [kineticDensity, filled, project]
  have hkin : kinetic (periodic d unitPeriod) (filled d) = 0 := by
    simp [kinetic, hz]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, hkin, ?_⟩
  · intro i
    refine ⟨memLp_const _, fun a => ⟨memLp_const _, ?_⟩⟩
    simpa only [filled, Function.comp_def, fderiv_const_apply, zero_apply]
      using weakPartial_of_C1 (axis (d := d) a) (f := fun _ => spinUp) contDiff_const
  · ext i k
    have hik : i = k := Subsingleton.elim _ _
    rw [Matrix.one_apply, ite_eq_left hik]
    simp [gram, filled, inner_self_eq_norm_sq_to_K, spinUp_norm]
  · exact Eventually.of_forall fun _ => ⟨spinUp, fun _ => ⟨1, (one_smul ℂ spinUp).symm⟩⟩
  · simp [filled_phase]
  · rw [hz]
    exact integrable_zero _ _ _
  · simp [energy, hkin, filled_phase]

end HubbardRegion

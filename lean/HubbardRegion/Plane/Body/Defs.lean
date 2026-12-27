-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.Defs
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.Defs
import all HubbardPlane.Body.Defs
public import HubbardRegion.Plane.Limit.Defs

/-! The coefficient-dependent estimates of HubbardPlane.Body.Defs with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

variable [Tuning]

open HubbardDoping.Spin HubbardDoping.Body

open scoped ComplexConjugate Matrix

variable {L : ℕ} [NeZero L]

def sharp_torQ (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (a : Fin 2) (s : ℕ) : ℝ :=
  1 / (s : ℝ) ^ 2 * ∑ x, sharp_formXY δ (chiP (χ x)) (chiP (χ (x + Pi.single a (s : ZMod L)))) (F (x + Pi.single a (s : ZMod L)) - F x)

def sharp_torQbar (δ : ℝ) (n₀ s₀ : ℕ) (χ F : T2 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (sharp_torQ δ χ F a)

end HubbardPlane

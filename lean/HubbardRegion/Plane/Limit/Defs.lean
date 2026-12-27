-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Limit.Defs
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Limit.Defs
import all HubbardPlane.Limit.Defs
public import HubbardRegion.Plane.Tuning

/-! The coefficient-dependent estimates of HubbardPlane.Limit.Defs with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

variable [Tuning]

open HubbardTexture (TorMom)

open scoped Matrix

open Classical in
def sharp_formXY (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ :=
  if projDist P P' ≤ δ ^ 2 then slopeA * sq2 v + slopeT / 2 * (sq2 (P *ᵥ v) + sq2 (P' *ᵥ v)) else sq2 v

end HubbardPlane

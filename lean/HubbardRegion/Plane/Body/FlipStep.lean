-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.FlipStep
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.FlipStep
import all HubbardPlane.Body.FlipStep
public import HubbardRegion.Plane.Flip.Isolate

/-! The coefficient-dependent estimates of HubbardPlane.Body.FlipStep with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

theorem sharp_free_arith {δ X D E : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hE : 0 ≤ E)
    (h : (1 - δ ^ 2) * X + (1 - δ ^ 2) * sharpK * D ≤ E) : (1 - δ) * X + δ / 4 * E ≤ E - (1 - δ) * sharpK * D := by
  have h1 : (1 + δ) * ((1 - δ) * X + (1 - δ) * sharpK * D) ≤ (1 + δ) * ((1 - δ / 4) * E) := by
    have h2 : E ≤ (1 + δ) * (1 - δ / 4) * E := le_mul_of_one_le_left hE (by nlinarith)
    linarith
  have h3 := le_of_mul_le_mul_left h1 (by linarith)
  linarith

end HubbardPlane

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Line.Defs
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Line.Defs
import all HubbardTexture.Line.Defs
public import HubbardRegion.Cubic.Tuning

/-! The coefficient-dependent estimates of HubbardTexture.Line.Defs with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open scoped ComplexConjugate

open HubbardDoping.Spin (ip)

def sharp_formA (χ v : Fin 2 → ℂ) : ℝ := slopeA * sq2 v + slopeT * ‖ip χ v‖ ^ 2

variable {L : ℕ} [NeZero L]

def sharp_lineQ (χ : ZMod L → Fin 2 → ℂ) (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ n : ZMod L, (sharp_formA (χ n) (F (n + s) - F n) + sharp_formA (χ (n + s)) (F (n + s) - F n))

def sharp_lineX (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) : ℝ :=
  ∑ n : ZMod L, sharp_formA (χ n) (lineF χ h (n + 1) - lineF χ h n)

end HubbardTexture

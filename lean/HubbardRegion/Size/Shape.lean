-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Result
public import HubbardRegion.ScaleExamples

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}
def bulk (d : Dim) (j : ℕ) := kappaConst d * (j:ℝ)
def skin (d : Dim) (j : ℕ) := (j:ℝ) ^ (1 - 1/d.toReal)

structure Bounds (d : Dim) (c C : ℝ) : Prop where
  pos : 0 < c
  large : c < C
  low : ∀ j : ℕ, 1 ≤ j → bulk d j + c * skin d j ≤ cost (whole d) j
  high : ∀ j : ℕ, 1 ≤ j → cost (whole d) j ≤ bulk d j + C * skin d j


end Size

end HubbardRegion
